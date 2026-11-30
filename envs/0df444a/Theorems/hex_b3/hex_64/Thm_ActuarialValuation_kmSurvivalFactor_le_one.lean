-- Prove2me | Theorems.hex_b3.hex_64.Thm_ActuarialValuation_kmSurvivalFactor_le_one
-- name    : ActuarialValuation.kmSurvivalFactor_le_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:37:16.159982+00:00
-- url     : https://prove2.me/theorems/b364a70d-1d29-425a-b4de-707769b75d04
-- title:
--   Kaplan-Meier product-limit survival: kmSurvivalFactor_le_one
-- statement:
--   Death events never increase the interval survival fraction. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   d\ge0,r>0\Rightarrow p\le1
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 267. Society of Actuaries, Mortality Differences by Handedness, Transactions of the Society of Actuaries 45 (1993), p. 267, https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf; Kaplan and Meier, Nonparametric Estimation from Incomplete Observations (1958), Journal of the American Statistical Association 53, pp. 457-481. Parent topic: At-risk exposure and deaths with administrative censoring, product-limit survival estimator and Greenwood variance correction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_46.hex_ac.Def_actuarial_kmSurvivalFactor

namespace ActuarialValuation

theorem kmSurvivalFactor_le_one (d r : ℝ) (hd : 0 ≤ d) (hr : 0 < r) : kmSurvivalFactor d r ≤ 1 := by sorry

end ActuarialValuation
