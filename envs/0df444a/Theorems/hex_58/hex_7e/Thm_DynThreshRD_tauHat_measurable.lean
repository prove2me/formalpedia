-- Prove2me | Theorems.hex_58.hex_7e.Thm_DynThreshRD_tauHat_measurable
-- name    : DynThreshRD.tauHat_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:33:44.083703+00:00
-- url     : https://prove2.me/theorems/587ea050-cede-5ad0-a66e-40e736a476e8
-- title:
--   Measurability of the empirical local-linear coefficient
-- statement:
--   Fix a response $R$, a sample size $n$, an observed horizon $T_n$, a nonnegative discount and a kernel satisfying Assumption 5(i). For fixed cutoff and bandwidth, the least-norm selection in regression (11) defines a Borel measurable statistic
--   $$D\longmapsto\widehat\tau^R(D).$$
--   This provides the random variables whose joint law occurs in (B.14), including samples with a singular empirical design.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, (11), p. 8, and (B.14), p. 33. Measurability detail for the mission’s least-norm convention.

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD
theorem tauHat_measurable (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp)
    (hγ : 0 ≤ γ) (hK : KernelOK K) :
    Measurable (fun D : Sample n => tauHat γ c K h Tn R D) := by sorry
end DynThreshRD
