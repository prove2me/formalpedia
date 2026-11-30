-- Prove2me | Theorems.hex_5e.hex_24.Thm_ActuarialValuation_kmSurvivalStep_exact
-- name    : ActuarialValuation.kmSurvivalStep_exact
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:44:14.475889+00:00
-- url     : https://prove2.me/theorems/5e24b7ca-1677-4a5a-8a30-cea31fef5c4e
-- title:
--   Kaplan-Meier product-limit survival: kmSurvivalStep_exact
-- statement:
--   An actuarial one-step survival update reproduces the exact finite product-limit estimate. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   S_{n+1}=S_np_n
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 267. Society of Actuaries, Mortality Differences by Handedness, Transactions of the Society of Actuaries 45 (1993), p. 267, https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf; Kaplan and Meier, Nonparametric Estimation from Incomplete Observations (1958), Journal of the American Statistical Association 53, pp. 457-481. Parent topic: At-risk exposure and deaths with administrative censoring, product-limit survival estimator and Greenwood variance correction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e7.hex_33.Def_actuarial_kmSurvival
import Definitions.hex_80.hex_fb.Def_actuarial_kmSurvivalStep

namespace ActuarialValuation

theorem kmSurvivalStep_exact (r d : ℕ → ℝ) (n : ℕ) : kmSurvivalStep (kmSurvival r d n) (d n) (r n) = kmSurvival r d (n+1) := by sorry

end ActuarialValuation
