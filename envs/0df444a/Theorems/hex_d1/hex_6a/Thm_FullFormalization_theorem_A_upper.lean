-- Prove2me | Theorems.hex_d1.hex_6a.Thm_FullFormalization_theorem_A_upper
-- name    : FullFormalization.theorem_A_upper
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T07:37:15.291818+00:00
-- url     : https://prove2.me/theorems/d16a79f1-b5b7-4939-b5f7-fdb1305008a9
-- title:
--   Theorem A upper bound in general L, R form
-- statement:
--   The general upper bound of Theorem A: for an admissible $f$ — convex and differentiable on a complete real inner product space, with globally $L$-Lipschitz gradient, $L > 0$, global minimiser $x_\star$ and $\|x_0 - x_\star\| \le R$ — the rational-momentum Nesterov output $x_N$ satisfies
--
--   $$f(x_N) - f(x_\star) \;\le\; \frac{2LR^2}{N^2 + 7N + 4},$$
--
--   for every $N \ge 1$ and $R > 0$, where $L$ is the smoothness constant and $R$ the radius bounding the initial distance to the optimum.
--
--   It is the normalised bound (17.1) transported along the scaling (32.1): the normalised function $f_N(y) = (f(x_\star + Ry) - f_\star)/(LR^2)$ is `NormalizedAtZero`, the two trajectories correspond by $x_k = x_\star + R\,x_k^{N}$, and $\|x_0 - x_\star\| \le R$ makes the normalised starting point lie in the unit ball.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §19 eq. (19.1), with the scaling (32.1) of §32; Lean: FullFormalization.TheoremA lines 318-461

-- Generated from F:/20261008/FullFormalization\FullFormalization\TheoremA.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.TheoremA

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`.
  Theorem A (source lines 17-56, boxed at line 3002) assembled from the pieces
  that are already verified elsewhere in this development.

  The three layers:

  * `nag_upper_bound_normalized` — (1.1)/(17.1) in the normalised setting
    `L = 1`, `x⋆ = 0`, `f⋆ = 0`, where the initial point is `r` and the radius is
    `‖r‖`: `F_N - f⋆ = F_N ≤ τ_N ‖r‖²`.  For `N ≥ 2` this is the master
    certificate (7.1) of section 12 — `CertificateIdentities` (9.1), (10.1),
    (11.1), (11.2) fed into `MasterCertificate.telescope` — combined with the
    nonnegativity of the interpolation residual (2.2), of the square terms
    (sections 14-16) and of the weights (section 13).  For `N = 1` it is the
    dedicated certificate (18.1) of section 18 (`NAGUpperBound.boundary_bound`),
    whose value `1/6` is exactly `τ_1`, so the two branches join without gap.

  * `theorem_A_upper` — the general `L, R` form (19.1)/(32.1).  Given an
    admissible `f` with optimiser `x⋆` and `‖x₀ - x⋆‖ ≤ R`, the normalised
    function is `f_N y = (f (x⋆ + R y) - f⋆)/(L R²)`, which is
    `NormalizedAtZero`; `Scaling.gradient_scaled` and `Scaling.differentiable_scaled`
    (with the local `gradient_normalized`/`gradient_const_add`) show that both
    NAG trajectories are related by `x_k = x⋆ + R · x_k^N` (proved directly, as
    in `Scaling.nag_pair_scaled`, but starting from the general `x₀`), and
    `nag_upper_bound_normalized` applied to `f_N` then gives the bound.

  * `theorem_A_attainment` / `theorem_A` / `theorem_A_sup` — the equality case of
    section 20: the one-dimensional Huber function (`Huber1D.huber_attainment`)
    is `NormalizedAtZero` and attains `τ_N` exactly.  **The supremum claim is
    stated in both forms**: `theorem_A_sup` is the literal `sSup` statement, and
    `theorem_A` is the equivalent pair "every admissible function satisfies the
    upper bound" ∧ "some admissible function attains it".  The pair form is the
    one used to *prove* the supremum (upper half + attained value), and the two
    forms are equivalent, so neither weakens the mathematics.
    (`theorem_A_attainment_admissible` records the same attainment in the
    source's own `Admissible`-class vocabulary.)

  **Scalar-multiplication pitfall** (hit three times earlier in this project):
  a bare `(1/2) • v` elaborates the numeral at type `ℕ`.  Every scalar in this
  file is written with an explicit `ℝ` ascription, e.g. `((1 : ℝ) / 2) • v`.

  Nothing is postulated: no `sorry`, `admit`, `axiom` or `unsafe`.
-/

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Definitions.hex_3d.hex_76.Def_Certificate
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_1b.hex_e5.Def_Huber1D
import Definitions.hex_5c.hex_18.Def_NAGUpperBound
import Definitions.hex_1a.hex_87.Def_Positivity
import Definitions.hex_6a.hex_9f.Def_RationalNAG
import Definitions.hex_27.hex_ab.Def_Scaling
import Definitions.hex_3a.hex_b9.Def_TheoremA
import Theorems.hex_99.hex_83.Thm_FullFormalization_D_diff
import Theorems.hex_6b.hex_ce.Thm_FullFormalization_D_diff_prime
import Theorems.hex_d4.hex_7e.Thm_FullFormalization_D_ne_zero
import Theorems.hex_3c.hex_f6.Thm_FullFormalization_D_pos
import Theorems.hex_01.hex_95.Thm_FullFormalization_D_succ
import Theorems.hex_13.hex_78.Thm_FullFormalization_D_zero_capital
import Theorems.hex_90.hex_a7.Thm_FullFormalization_H_last_eq_d
import Theorems.hex_7e.hex_18.Thm_FullFormalization_H_last_eq_d_prime
import Theorems.hex_ba.hex_70.Thm_FullFormalization_H_pos_capital
import Theorems.hex_97.hex_68.Thm_FullFormalization_H_sub_H_pred
import Theorems.hex_f2.hex_0d.Thm_FullFormalization_H_sub_H_pred_prime
import Theorems.hex_8d.hex_fe.Thm_FullFormalization_H_zero
import Theorems.hex_cf.hex_92.Thm_FullFormalization_Ival_nonneg
import Theorems.hex_bd.hex_a9.Thm_FullFormalization_Pbeta_pos
import Theorems.hex_57.hex_49.Thm_FullFormalization_Qbeta_pos
import Theorems.hex_7d.hex_60.Thm_FullFormalization_a_eq
import Theorems.hex_ca.hex_7b.Thm_FullFormalization_a_last
import Theorems.hex_27.hex_5e.Thm_FullFormalization_a_pos
import Theorems.hex_24.hex_fe.Thm_FullFormalization_alpha_pos
import Theorems.hex_17.hex_89.Thm_FullFormalization_b_eq
import Theorems.hex_0b.hex_99.Thm_FullFormalization_b_last_eq
import Theorems.hex_d2.hex_89.Thm_FullFormalization_b_pos
import Theorems.hex_87.hex_63.Thm_FullFormalization_b_zero
import Theorems.hex_33.hex_84.Thm_FullFormalization_betaT_eq
import Theorems.hex_d0.hex_95.Thm_FullFormalization_betaT_num_shift
import Theorems.hex_89.hex_fa.Thm_FullFormalization_betaT_pos
import Theorems.hex_84.hex_2b.Thm_FullFormalization_beta_eq_P
import Theorems.hex_b3.hex_00.Thm_FullFormalization_beta_pos
import Theorems.hex_5b.hex_6e.Thm_FullFormalization_boundary_N_eq_one
import Theorems.hex_52.hex_b9.Thm_FullFormalization_boundary_bound
import Theorems.hex_4c.hex_41.Thm_FullFormalization_comp_smul_one
import Theorems.hex_05.hex_fc.Thm_FullFormalization_convexOn_le_gradient
import Theorems.hex_48.hex_37.Thm_FullFormalization_d_mono
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_d0.hex_a9.Thm_FullFormalization_d_one
import Theorems.hex_ed.hex_dc.Thm_FullFormalization_d_sub_pred
import Theorems.hex_46.hex_e6.Thm_FullFormalization_d_succ_sub
import Theorems.hex_16.hex_fd.Thm_FullFormalization_d_zero
import Theorems.hex_74.hex_6b.Thm_FullFormalization_descent_lemma
import Theorems.hex_f1.hex_df.Thm_FullFormalization_differentiable_inner_const
import Theorems.hex_64.hex_ae.Thm_FullFormalization_differentiable_scaled
import Theorems.hex_df.hex_d6.Thm_FullFormalization_endpoint_identity
import Theorems.hex_53.hex_e9.Thm_FullFormalization_gradient_add_const
import Theorems.hex_1a.hex_a1.Thm_FullFormalization_gradient_congr
import Theorems.hex_18.hex_2a.Thm_FullFormalization_gradient_const_add
import Theorems.hex_47.hex_94.Thm_FullFormalization_gradient_inner_const
import Theorems.hex_69.hex_e0.Thm_FullFormalization_gradient_normalized
import Theorems.hex_df.hex_3a.Thm_FullFormalization_gradient_scaled
import Theorems.hex_52.hex_f7.Thm_FullFormalization_gradient_sub
import Theorems.hex_3a.hex_d8.Thm_FullFormalization_gradient_sub_inner
import Theorems.hex_c0.hex_b8.Thm_FullFormalization_h_at_N
import Theorems.hex_90.hex_2d.Thm_FullFormalization_h_last
import Theorems.hex_a8.hex_3d.Thm_FullFormalization_h_last_prime
import Theorems.hex_45.hex_bd.Thm_FullFormalization_h_pos
import Theorems.hex_6d.hex_5b.Thm_FullFormalization_h_rec
import Theorems.hex_66.hex_ec.Thm_FullFormalization_hasFDerivAt_scaledArg
import Theorems.hex_e7.hex_a7.Thm_FullFormalization_initial_identity
import Theorems.hex_d8.hex_7a.Thm_FullFormalization_interior_identity
import Theorems.hex_d1.hex_c3.Thm_FullFormalization_mom_zero
import Theorems.hex_68.hex_d3.Thm_FullFormalization_nagX_succ
import Theorems.hex_a9.hex_e5.Thm_FullFormalization_nagX_succ_prime
import Theorems.hex_c8.hex_0b.Thm_FullFormalization_nagX_zero
import Theorems.hex_2e.hex_7f.Thm_FullFormalization_nagY_succ
import Theorems.hex_44.hex_4a.Thm_FullFormalization_nagY_succ_one
import Theorems.hex_3e.hex_57.Thm_FullFormalization_nagY_zero
import Theorems.hex_ce.hex_0b.Thm_FullFormalization_nag_upper_bound_normalized
import Theorems.hex_cf.hex_95.Thm_FullFormalization_scaledArg_add_smul
import Theorems.hex_d9.hex_65.Thm_FullFormalization_scaledArg_apply
import Theorems.hex_f8.hex_5c.Thm_FullFormalization_scaled_apply
import Theorems.hex_f8.hex_79.Thm_FullFormalization_tau_eq_inv
import Theorems.hex_fa.hex_3d.Thm_FullFormalization_tau_one
import Theorems.hex_96.hex_bb.Thm_FullFormalization_tau_pos
import Theorems.hex_28.hex_5b.Thm_FullFormalization_telescope
import Theorems.hex_38.hex_30.Thm_FullFormalization_terminal_identity
import Theorems.hex_53.hex_e0.Thm_FullFormalization_toDual_smul_real
import Theorems.hex_de.hex_0c.Thm_FullFormalization_two_d_add_one

open scoped Gradient RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace FullFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### (1.1) / (17.1): the upper bound in the normalised setting -/



/-! ### Auxiliary gradient lemmas for the scaling (32.1) -/











/-! ### (19.1): the general `L, R` upper bound -/



/-! ### (20.4): the matching lower bound, and Theorem A -/











end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem FullFormalization.theorem_A_upper {f : E → ℝ} {L R : ℝ} {x₀ xstar : E}
    (A : Admissible L R f x₀ xstar) (hR : 0 < R) (N : ℕ) (hN : 1 ≤ N) :
    f (nagX f L x₀ N) - f xstar ≤ 2 * L * R ^ 2 / ((N : ℝ) ^ 2 + 7 * (N : ℝ) + 4) := by sorry
