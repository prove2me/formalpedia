-- Prove2me | Theorems.hex_8a.hex_c6.Thm_FullFormalization_foldl_incumbent_zero
-- name    : FullFormalization.foldl_incumbent_zero
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T05:44:48.941857+00:00
-- url     : https://prove2.me/theorems/8ac6b273-c848-47ad-981c-7532931964c8
-- title:
--   The strict-comparison incumbent stays at the origin in the opening phase
-- statement:
--   Let $N$ be a natural number, $o$ an oracle on $\mathbb{R}^{2N+1}$ and $l$ a list of queried grid points, and suppose no queried point strictly improves on the origin: $\neg(o.\mathrm{value}(q) < o.\mathrm{value}(0))$ for every $q \in l$. Then folding the strict-improvement update over $l$ starting from $0$ leaves the incumbent at $0$:
--   $$ \Bigl(\forall q \in l,\ \neg\bigl(o.\mathrm{value}(q) < o.\mathrm{value}(0)\bigr)\Bigr) \;\Longrightarrow\; l.\mathrm{foldl}\ \bigl(b,q \mapsto \mathrm{if}\ o.\mathrm{value}(q) < o.\mathrm{value}(b)\ \mathrm{then}\ q\ \mathrm{else}\ b\bigr)\ 0 \;=\; 0. $$
--   Here $o.\mathrm{value}$ is the observed objective value at a queried point and the fold is the incumbent update of the grid-then-refine opening phase. The hypothesis holds on the extremizer because every nonzero grid query $z$ satisfies $f_N(z) = B_N + \tfrac12\|z\|^{2} > B_N = f_N(0)$ (30.1).
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §30, eq. (30.1) and the opening-phase decision logic (lines 2599–2615); Lean: FullFormalization.CommonExtremizer lines 597–608

-- Generated from F:/20261008/FullFormalization\FullFormalization\CommonExtremizer.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.CommonExtremizer

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`, sections 27-31:
  the common extremizer that gives the lower bound of Theorem B.

  The setting is section 23: `L = 1`, `R = 1`, `x_init = 0`, and the ambient
  space is `EuclideanSpace ℝ (Fin D)` with `D = 2N+1`.  Section 24 produces the
  unit *hidden direction* `u` (first `N` coordinates zero, orthogonal to every
  predetermined random-search query), and sections 25-26 build the extremal
  function

      f_N(z) = H_c(⟪u,z⟫ - 1) + (1/2)‖z - ⟪u,z⟫ u‖²,   c = 1/(2 d_N + 1),

  which is convex, differentiable, globally 1-smooth, with unique minimiser `u`
  and `f_N(u) = 0` (`LiftedHuber.lean`).  This file runs the five strategies on
  that one function:

  * (27) the rational-NAG iterates are `x_k = d_k c u` for `k ≤ N`, all in the
    Huber linear region `⟪u,x_k⟫ = d_k c ≤ d_N c < 1 - c`, and
    `q_{NAG,N}(f_N) = 1/(2(2 d_N+1)) = tau_N` — the *upper* bound is attained;
  * (28) GD with step `1/L = 1` outputs `N c u`, and
    `q_{GD,N} - tau_N = (d_N - N)/(2 d_N+1)²  ≥ 0`; half-GD outputs `(Nc/2) u`
    with `q_{halfGD,N} - tau_N = (d_N - N/2)/(2 d_N+1)² ≥ 0`;
  * (29) every fixed-seed query lies in `u^⊥`, so `f_N(q_i) = B_N + ½‖q_i‖² ≥ B_N`;
    the output is one of the queries, so `q_{rand,N} ≥ B_N > tau_N`;
  * (30) every grid-then-refine query touches only the first `N` coordinates,
    hence lies in `u^⊥`; `f_N(z) = B_N + ½‖z‖²` there, so the origin stays the
    incumbent through both phases — the decision logic is *proved*, not assumed —
    and `q_{grid,N} = B_N > tau_N`;
  * (31) the minimum of the five losses is therefore exactly `tau_N`: the
    portfolio value coincides with the NAG value on this single function.

  Everything is proved for an arbitrary unit `u` with vanishing first `N`
  coordinates and an arbitrary orthogonal query list, so the construction is
  uniform in `u`; `exists_extremizer` then produces such a `u` from
  `HiddenDirection.exists_unit_hidden_direction`, and `theoremB_sup_eq_tau`
  turns the result into the `sup = tau_N` statement given the universal upper
  bound of section 22 as a hypothesis.

  Nothing is postulated: no `sorry`, `admit`, `axiom` or `unsafe`.
-/

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Definitions.hex_3d.hex_76.Def_Certificate
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_1c.hex_2b.Def_CommonExtremizer
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_0f.hex_a1.Def_GradientStrategies
import Definitions.hex_06.hex_d0.Def_GridRefine
import Definitions.hex_fb.hex_92.Def_HiddenDirection
import Definitions.hex_e7.hex_6c.Def_LiftedHuber
import Definitions.hex_04.hex_e0.Def_PortfolioDefinitions
import Definitions.hex_68.hex_51.Def_RandomSearch
import Definitions.hex_6a.hex_9f.Def_RationalNAG

open scoped Gradient RealInnerProductSpace Topology
open Set

set_option linter.unusedSectionVars false

namespace FullFormalization

noncomputable section

/-! ### Scalars: the cutoff `c = 1/(2 d_N+1)` and the value `B_N` -/





















/-! ### The value of `f_N` on vectors orthogonal to `u`

`LiftedHuber.liftedHuber_eq` gives `f_N(z) = H_c(⟪u,z⟫-1) + ½‖z - ⟪u,z⟫u‖²`;
on `u^⊥` the first term is the constant `H_c(-1) = c - c²/2 = B_N` (26.5)-(26.6)
and the second is `½‖z‖²`. -/







/-! ### The hidden direction and the first-coordinate support

`HiddenDirection.exists_unit_hidden_direction` supplies `u` with `‖u‖ = 1`,
`u j = 0` for every coordinate `j` with `j < N`, and `⟪u, q i⟫ = 0` for every
predetermined query.  Vectors whose coordinates `≥ N` vanish are exactly the
vectors of the source's "first `N` coordinate directions", and they are all
orthogonal to `u`. -/















/-! ### Section 27: the NAG trajectory on the extremizer -/

















/-! ### Section 28: the two gradient-descent strategies -/

























/-! ### Section 29: fixed-seed random search -/











/-! ### Section 30: grid-then-refine -/



























/-! ### Section 31: the five algorithms combined -/























end

end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace Topology
open Set
set_option linter.unusedSectionVars false

theorem FullFormalization.foldl_incumbent_zero (N : ℕ) (o : Oracle (GridSpace N)) (l : List (GridSpace N))
    (h : ∀ q ∈ l, ¬ (o.value q < o.value 0)) :
    l.foldl (fun b q => if o.value q < o.value b then q else b) 0 = 0 := by sorry
