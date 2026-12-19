-- Prove2me | Theorems.hex_57.hex_40.Thm_DynThreshRD_component_consistency
-- name    : DynThreshRD.component_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:24:41.574857+00:00
-- url     : https://prove2.me/theorems/5740dc3b-51eb-575e-8f70-5234734ed1ee
-- title:
--   Component convergence and strict positivity of the limiting first stage
-- statement:
--   Under the conditions of Theorem 4, each separate empirical outcome or treatment coefficient converges in probability to its corresponding population jump. The discounted cutoff density and limiting treatment coefficient are strictly positive.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Theorem 4, p. 9, and (B.13). Extracted from accepted Theorem 4 proof f4366a69-a820-44dd-b65d-7e3a0cf09842.

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

namespace DynThreshRD
theorem component_consistency (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hc : Thm4Conditions M T γ c f K h Tn) :
    0 < Fdens M T γ c f c ∧ 0 < tauR M T γ c f .A ∧
    ∀ R : Resp, ConvInProb (sampleLaw M c) (fun n D => tauHat γ c K (h n) (Tn n) R D) (tauR M T γ c f R) := by sorry
end DynThreshRD
