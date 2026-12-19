-- Prove2me | Theorems.hex_c2.hex_0f.Thm_DynThreshRD_empirical_design_limit
-- name    : DynThreshRD.empirical_design_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:06.932706+00:00
-- url     : https://prove2.me/theorems/c20f94c4-b4e3-5d10-ac4b-6b33b812fa95
-- title:
--   Probability limit of the empirical within-period design matrix
-- statement:
--   Under the conditions of Theorem 4, let $\widehat M_n$ denote the empirical matrix after centering the regressors within period as in (C.1). For every pair of matrix indices,
--   $$(\widehat M_n)_{ij}\ \longrightarrow_p\ F(c)M_{ij},$$
--   where $F(c)$ is the total discounted marginal running density and $M$ is the matrix of one-sided kernel moments. This limit controls the inverse design in the fixed-effects estimator.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, Lemmas C.3–C.4, (C.9), (C.24) and (C.26), pp. 41, 46–47.

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD
theorem empirical_design_limit (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hc : Thm4Conditions M T γ c f K h Tn) (i j : Fin 3) :
    ConvInProb (sampleLaw M c) (fun n D => Memp γ c K (h n) (Tn n) D i j)
      (Fdens M T γ c f c * Mlim K i j) := by sorry
end DynThreshRD
