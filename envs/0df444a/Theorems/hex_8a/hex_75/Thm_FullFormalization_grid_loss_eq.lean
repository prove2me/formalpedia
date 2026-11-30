-- Prove2me | Theorems.hex_8a.hex_75.Thm_FullFormalization_grid_loss_eq
-- name    : FullFormalization.grid_loss_eq
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T07:02:02.571172+00:00
-- url     : https://prove2.me/theorems/8a7545e9-74e2-4d73-b4a8-dcddba826160
-- title:
--   The grid strategy's loss on the common extremizer equals $B_N$ (30.2)
-- statement:
--   Let $N \ge 1$ and let $u$ be a unit vector of the grid space $\mathrm{GridSpace}\, N$ whose first $N$ coordinates vanish. On the common extremal function $f_N = \mathrm{liftedHuber}\, u\, N$ (minimiser $u$, minimum value $0$), the grid-then-refine strategy attains the normalised loss
--   $$q_{\mathrm{grid}, N}(f_N) = B_N\!\left(\frac{1}{2 d_N + 1}\right) = c - \frac{c^2}{2},$$
--   with $c = 1/(2 d_N + 1)$ and $B_N$ as in (26.6). In particular the grid strategy does not beat the NAG rate $\tau_N$ on this single function, which is the grid half of the combined lower bound of section 31.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §30, eq. (30.2); Lean: FullFormalization.CommonExtremizer lines 676-683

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
import Theorems.hex_46.hex_96.Thm_FullFormalization_Hc_of_abs_le
import Theorems.hex_2a.hex_d9.Thm_FullFormalization_Hc_of_le_abs
import Theorems.hex_8c.hex_bd.Thm_FullFormalization_Hc_zero
import Theorems.hex_ab.hex_0c.Thm_FullFormalization_axisVecOf_apply
import Theorems.hex_7e.hex_5b.Thm_FullFormalization_axisVecOf_apply_eq_zero
import Theorems.hex_e7.hex_59.Thm_FullFormalization_axisVecOf_of_lt
import Theorems.hex_4f.hex_23.Thm_FullFormalization_axisVec_apply
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_8a.hex_c6.Thm_FullFormalization_foldl_incumbent_zero
import Theorems.hex_e1.hex_f8.Thm_FullFormalization_grid_out_eq_zero
import Theorems.hex_00.hex_e8.Thm_FullFormalization_hasFirstSupport_probeAt
import Theorems.hex_ac.hex_46.Thm_FullFormalization_hasFirstSupport_refineCandidate
import Theorems.hex_7b.hex_01.Thm_FullFormalization_hasFirstSupport_zero
import Theorems.hex_99.hex_8d.Thm_FullFormalization_inner_eq_zero_of_hasFirstSupport
import Theorems.hex_50.hex_08.Thm_FullFormalization_inner_u_self
import Theorems.hex_3a.hex_b5.Thm_FullFormalization_le_gridDim
import Theorems.hex_f6.hex_39.Thm_FullFormalization_liftedHuberWith_self
import Theorems.hex_e0.hex_b1.Thm_FullFormalization_liftedHuber_c_le_one
import Theorems.hex_48.hex_8d.Thm_FullFormalization_liftedHuber_c_pos
import Theorems.hex_1e.hex_06.Thm_FullFormalization_liftedHuber_eq
import Theorems.hex_76.hex_00.Thm_FullFormalization_liftedHuber_eq_BN_of_hasFirstSupport
import Theorems.hex_50.hex_a4.Thm_FullFormalization_liftedHuber_eq_BN_of_inner_zero
import Theorems.hex_8c.hex_95.Thm_FullFormalization_liftedHuber_self
import Theorems.hex_51.hex_8c.Thm_FullFormalization_liftedHuber_zero
import Theorems.hex_0f.hex_53.Thm_FullFormalization_liftedHuber_zero_le_of_hasFirstSupport
import Theorems.hex_66.hex_69.Thm_FullFormalization_lt_gridDim
import Theorems.hex_15.hex_2a.Thm_FullFormalization_openBest_eq_zero
import Theorems.hex_26.hex_56.Thm_FullFormalization_openQueries_support
import Theorems.hex_44.hex_ad.Thm_FullFormalization_opening_le_half
import Theorems.hex_bd.hex_a0.Thm_FullFormalization_probeAt_apply_eq_zero
import Theorems.hex_d8.hex_4e.Thm_FullFormalization_probeAt_apply_eq_zero_of_opening
import Theorems.hex_4d.hex_bf.Thm_FullFormalization_probeAt_of_ne_zero
import Theorems.hex_0d.hex_b0.Thm_FullFormalization_probeAt_zero
import Theorems.hex_2f.hex_ae.Thm_FullFormalization_probeAxis_lt_of_ne_zero_of_lt_opening
import Theorems.hex_8d.hex_bb.Thm_FullFormalization_refineAxis_eq_of_lt
import Theorems.hex_41.hex_ef.Thm_FullFormalization_refineCandidate_apply_of_ge
import Theorems.hex_9a.hex_91.Thm_FullFormalization_refineLoop_succ
import Theorems.hex_25.hex_16.Thm_FullFormalization_refineLoop_zero_incumbent
import Theorems.hex_0d.hex_5a.Thm_FullFormalization_u_apply_eq_zero_of_lt
import Theorems.hex_88.hex_ff.Thm_FullFormalization_value_zero_le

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

theorem FullFormalization.grid_loss_eq (N : ℕ) (hN : 1 ≤ N) (u : GridSpace N) (hu : ‖u‖ = 1)
    (hfirst : ∀ i : Fin N, u (Fin.castLE (le_gridDim N) i) = 0) :
    qLoss 1 1 (liftedHuber u N) (liftedHuber u N u)
      (GridRefine.out N (oracleOf (liftedHuber u N))) = BN N (1 / (2 * d N + 1)) := by sorry
