-- Prove2me | Theorems.hex_6f.hex_ba.Thm_FullFormalization_theorem_A_sup
-- name    : FullFormalization.theorem_A_sup
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T07:34:59.825869+00:00
-- url     : https://prove2.me/theorems/6fba9b01-2c58-4d53-9dff-14f835c51460
-- title:
--   Theorem A: supremum of the normalized excess loss equals τ_N
-- statement:
--   The literal supremum form of Theorem A: over all `NormalizedAtZero` functions, the normalised excess loss at the rational-momentum Nesterov output $x_N$ has supremum exactly $\tau_N$.
--
--   $$\sup\Big\{\, \frac{f(x_N) - f(0)}{R^2} \;:\; f \text{ is } \texttt{NormalizedAtZero} \,\Big\} = \tau_N = \frac{2}{N^2 + 7N + 4},$$
--
--   where $R > 0$ is the radius of the normalised initial condition, $x_N$ the NAG output, $f(0) = f^\star$ the optimal value and $N \ge 1$ the step count.
--
--   The upper half of the supremum is `theorem_A_upper_normalized`, built on the master telescoping certificate (7.1) for $N \ge 2$ and the dedicated boundary certificate (18.1) for $N = 1$; the value $\tau_N$ is attained by `theorem_A_attainment`. Together with the pair form `theorem_A` the two statements are equivalent.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §17-20, eq. (17.1), (19.1), (20.4) and boxed statement (A); Lean: FullFormalization.TheoremA lines 522-542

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
import Theorems.hex_05.hex_fc.Thm_FullFormalization_convexOn_le_gradient
import Theorems.hex_48.hex_37.Thm_FullFormalization_d_mono
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_d0.hex_a9.Thm_FullFormalization_d_one
import Theorems.hex_ed.hex_dc.Thm_FullFormalization_d_sub_pred
import Theorems.hex_46.hex_e6.Thm_FullFormalization_d_succ_sub
import Theorems.hex_16.hex_fd.Thm_FullFormalization_d_zero
import Theorems.hex_a7.hex_77.Thm_FullFormalization_deriv_huber
import Theorems.hex_74.hex_6b.Thm_FullFormalization_descent_lemma
import Theorems.hex_f1.hex_df.Thm_FullFormalization_differentiable_inner_const
import Theorems.hex_df.hex_d6.Thm_FullFormalization_endpoint_identity
import Theorems.hex_47.hex_94.Thm_FullFormalization_gradient_inner_const
import Theorems.hex_52.hex_f7.Thm_FullFormalization_gradient_sub
import Theorems.hex_3a.hex_d8.Thm_FullFormalization_gradient_sub_inner
import Theorems.hex_c0.hex_b8.Thm_FullFormalization_h_at_N
import Theorems.hex_90.hex_2d.Thm_FullFormalization_h_last
import Theorems.hex_a8.hex_3d.Thm_FullFormalization_h_last_prime
import Theorems.hex_45.hex_bd.Thm_FullFormalization_h_pos
import Theorems.hex_6d.hex_5b.Thm_FullFormalization_h_rec
import Theorems.hex_7f.hex_10.Thm_FullFormalization_hasDerivAt_huber
import Theorems.hex_c2.hex_53.Thm_FullFormalization_hasDerivAt_huber_pos
import Theorems.hex_26.hex_40.Thm_FullFormalization_hasDerivAt_linear
import Theorems.hex_c0.hex_5a.Thm_FullFormalization_hasDerivAt_neglinear
import Theorems.hex_be.hex_94.Thm_FullFormalization_hasDerivAt_sq_div_two
import Theorems.hex_95.hex_20.Thm_FullFormalization_huberC_le_traj
import Theorems.hex_fa.hex_4d.Thm_FullFormalization_huberC_mul
import Theorems.hex_13.hex_8d.Thm_FullFormalization_huberC_pos
import Theorems.hex_7e.hex_29.Thm_FullFormalization_huberC_sq
import Theorems.hex_a4.hex_7c.Thm_FullFormalization_huberC_sub
import Theorems.hex_94.hex_2c.Thm_FullFormalization_huberClamp_lipschitz
import Theorems.hex_0c.hex_3b.Thm_FullFormalization_huberClamp_mono
import Theorems.hex_92.hex_f4.Thm_FullFormalization_huberClamp_of_abs_lt
import Theorems.hex_02.hex_26.Thm_FullFormalization_huberClamp_of_c_le
import Theorems.hex_cf.hex_c3.Thm_FullFormalization_huberClamp_of_le_neg
import Theorems.hex_b7.hex_38.Thm_FullFormalization_huberE_succ
import Theorems.hex_d3.hex_dc.Thm_FullFormalization_huberE_zero
import Theorems.hex_fa.hex_55.Thm_FullFormalization_huber_algebra
import Theorems.hex_06.hex_2a.Thm_FullFormalization_huber_convex
import Theorems.hex_84.hex_48.Thm_FullFormalization_huber_diff
import Theorems.hex_eb.hex_f0.Thm_FullFormalization_huber_final_value
import Theorems.hex_35.hex_0e.Thm_FullFormalization_huber_in_linear_region
import Theorems.hex_06.hex_83.Thm_FullFormalization_huber_min
import Theorems.hex_72.hex_df.Thm_FullFormalization_huber_nonneg
import Theorems.hex_07.hex_58.Thm_FullFormalization_huber_of_abs_le
import Theorems.hex_07.hex_94.Thm_FullFormalization_huber_of_c_le
import Theorems.hex_db.hex_fb.Thm_FullFormalization_huber_of_le_neg
import Theorems.hex_a6.hex_a5.Thm_FullFormalization_huber_smooth
import Theorems.hex_1c.hex_34.Thm_FullFormalization_huber_traj
import Theorems.hex_c5.hex_97.Thm_FullFormalization_huber_traj_pair
import Theorems.hex_99.hex_86.Thm_FullFormalization_huber_zero
import Theorems.hex_6d.hex_cf.Thm_FullFormalization_huber_zero_fun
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
import Theorems.hex_f8.hex_79.Thm_FullFormalization_tau_eq_inv
import Theorems.hex_fa.hex_3d.Thm_FullFormalization_tau_one
import Theorems.hex_28.hex_5b.Thm_FullFormalization_telescope
import Theorems.hex_38.hex_30.Thm_FullFormalization_terminal_identity
import Theorems.hex_fb.hex_46.Thm_FullFormalization_theorem_A_attainment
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





/-- Theorem A, upper half in normalised form: every `NormalizedAtZero` function
satisfies `(f(x_N) - f 0)/R² ≤ τ_N`.  This is `nag_upper_bound_normalized` with
the radius divided out. -/
theorem theorem_A_upper_normalized (N : ℕ) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∀ f : ℝ → ℝ, NormalizedAtZero f → (f (nagX f 1 R N) - f 0) / R ^ 2 ≤ tau N := by
  intro f hf
  have hb := nag_upper_bound_normalized hf R N hN
  rw [hf.value_at_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hR] at hb
  rw [div_le_iff₀ (pow_pos hR 2), hf.value_at_zero, sub_zero]
  exact hb





end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem FullFormalization.theorem_A_sup (N : ℕ) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    sSup {v : ℝ | ∃ f : ℝ → ℝ, NormalizedAtZero f ∧
      v = (f (nagX f 1 R N) - f 0) / R ^ 2} = tau N := by sorry
