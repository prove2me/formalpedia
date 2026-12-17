-- Prove2me | Theorems.hex_90.hex_e4.Thm_Sublemma_MO_mo_475748
-- name    : Sublemma.MO.mo_475748
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:07.45135+00:00
-- url     : https://prove2.me/theorems/90e49ea3-19d7-5ddb-904e-02ccbe83accd
-- title:
--   Bounding the norm of a sum of fourth-order Gaussian vectors
-- statement:
--   # Bounding the norm of a sum of fourth-order Gaussian vectors
--
--   Source: https://mathoverflow.net/questions/475748
--   Credit: @cyanseek
--
--   The eigenvalues are variances in decreasing order. Independent standard normal
--   coordinates, multiplied by their standard deviations, give independent samples
--   with the required diagonal covariance, including singular covariance matrices.
--   In `boundAt n k`, the sample size is `n+1` and the dimension is `k+1`.
--   The first assertion is the proposed uniform probability bound. The second is
--   the update allowing constants and an asymptotic threshold for each fixed
--   upper bound on the dimension/sample-size ratio.
-- source:
--   https://mathoverflow.net/questions/475748

import Mathlib
import Definitions.hex_03.hex_90.Def_Sublemma_Rem_mo_475748

set_option autoImplicit false

open Problem
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

namespace Sublemma.MO
theorem mo_475748 :
    (∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ n k : ℕ, boundAt n k C p) ∧
    (∀ K : ℝ, 0 < K → ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n+1 → (k+1 : ℝ) ≤ K * (n+1 : ℝ) → boundAt n k C p) := by sorry
end Sublemma.MO
