-- Prove2me | Theorems.hex_a2.hex_39.Thm_FullFormalization_halfgd_loss_ge
-- name    : FullFormalization.halfgd_loss_ge
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T07:32:39.980057+00:00
-- url     : https://prove2.me/theorems/a23959b1-5d5e-4690-a38e-29a146fc89c7
-- title:
--   Half-step GD is no better than NAG on the extremizer
-- statement:
--   On the common extremizer $f_N$ of §25–26, half-step gradient descent incurs a normalised loss at least the NAG guarantee: for every unit direction $u$ with $\|u\| = 1$,
--
--   $$\tau_N \;\le\; q_{\text{halfGD},N}(f_N) = \frac{f_N(z_{\text{halfGD}}) - f_N^{\star}}{R^{2}},$$
--
--   where $\tau_N = 1/(2(2d_N+1))$ is the NAG value attained by the rational-momentum method, $z_{\text{halfGD}} = (Nc/2)\,u$ is the half-GD output with cutoff $c = 1/(2d_N+1)$, $d_j = j(j+7)/8$ is the coefficient sequence, $R$ the radius and $f_N^{\star} = 0$. This is the inequality form of source (28.2), showing half-GD cannot improve on NAG on this single function.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §28, eq. (28.2); Lean: FullFormalization.CommonExtremizer lines 496-502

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
import Theorems.hex_82.hex_9b.Thm_FullFormalization_clip_eq_max
import Theorems.hex_a0.hex_3c.Thm_FullFormalization_clip_le_left
import Theorems.hex_f2.hex_a6.Thm_FullFormalization_clip_neg
import Theorems.hex_16.hex_f3.Thm_FullFormalization_clip_pos
import Theorems.hex_a0.hex_02.Thm_FullFormalization_clip_self
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_53.hex_82.Thm_FullFormalization_d_sub_half_nat
import Theorems.hex_87.hex_43.Thm_FullFormalization_descentPoint_succ
import Theorems.hex_65.hex_14.Thm_FullFormalization_gradient_liftedHuberWith
import Theorems.hex_88.hex_f1.Thm_FullFormalization_gradient_liftedHuberWith_line
import Theorems.hex_44.hex_e2.Thm_FullFormalization_gradient_liftedHuber_line
import Theorems.hex_96.hex_34.Thm_FullFormalization_halfGD_out_eq
import Theorems.hex_90.hex_98.Thm_FullFormalization_halfGD_point_step_eq
import Theorems.hex_a6.hex_ff.Thm_FullFormalization_halfGD_point_succ
import Theorems.hex_54.hex_66.Thm_FullFormalization_halfGD_point_zero
import Theorems.hex_ab.hex_30.Thm_FullFormalization_halfGD_step_eq
import Theorems.hex_82.hex_a6.Thm_FullFormalization_halfgd_loss_sub
import Theorems.hex_f4.hex_b0.Thm_FullFormalization_halfgd_out
import Theorems.hex_13.hex_bb.Thm_FullFormalization_halfgd_trajectory
import Theorems.hex_f6.hex_f1.Thm_FullFormalization_hasDerivAt_Hc
import Theorems.hex_fb.hex_fb.Thm_FullFormalization_hasFDerivAt_Hc_inner
import Theorems.hex_da.hex_da.Thm_FullFormalization_hasFDerivAt_half_norm_sq
import Theorems.hex_b2.hex_70.Thm_FullFormalization_hasFDerivAt_liftedHuberWith
import Theorems.hex_9c.hex_dd.Thm_FullFormalization_hasFDerivAt_orthProj
import Theorems.hex_cd.hex_e7.Thm_FullFormalization_inner_orthProj
import Theorems.hex_9e.hex_d9.Thm_FullFormalization_inner_orthProj_left
import Theorems.hex_50.hex_08.Thm_FullFormalization_inner_u_self
import Theorems.hex_22.hex_8c.Thm_FullFormalization_le_d
import Theorems.hex_08.hex_5b.Thm_FullFormalization_liftedHuberWith_line
import Theorems.hex_f6.hex_39.Thm_FullFormalization_liftedHuberWith_self
import Theorems.hex_48.hex_8d.Thm_FullFormalization_liftedHuber_c_pos
import Theorems.hex_9a.hex_ff.Thm_FullFormalization_liftedHuber_line
import Theorems.hex_8c.hex_95.Thm_FullFormalization_liftedHuber_self
import Theorems.hex_5a.hex_3c.Thm_FullFormalization_nat_mul_c_le
import Theorems.hex_4d.hex_98.Thm_FullFormalization_oracleOf_gradient
import Theorems.hex_27.hex_3b.Thm_FullFormalization_orthProjL_apply
import Theorems.hex_f8.hex_79.Thm_FullFormalization_tau_eq_inv
import Theorems.hex_de.hex_0c.Thm_FullFormalization_two_d_add_one
import Theorems.hex_8e.hex_21.Thm_FullFormalization_two_d_add_one_pos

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

theorem FullFormalization.halfgd_loss_ge (N : ℕ) (u : GridSpace N) (hu : ‖u‖ = 1) :
    tau N ≤ qLoss 1 1 (liftedHuber u N) (liftedHuber u N u)
      (halfGD.out (oracleOf (liftedHuber u N)) 1 N) := by sorry
