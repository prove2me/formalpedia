-- Prove2me | Theorems.hex_95.hex_70.Thm_ThreeSum_TernaryParameters_alpha_formulas
-- name    : ThreeSum.TernaryParameters.alpha_formulas
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:55:26.722467+00:00
-- url     : https://prove2.me/theorems/9570bcdf-37f5-4548-8cbc-14de88948301
-- title:
--   Ternary Parameters: alpha formulas
-- statement:
--   The Ternary Parameters construction uses the alpha formulas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryParameters.lean#L381-L384
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryParameters.lean#L381-L384

import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_a8.hex_ca.Def_Submission_ThreeSum_TernaryParameters
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem ThreeSum.TernaryParameters.alpha_formulas :
    alpha0 = pi0 + pi1 / 2 + pi2 / 3 ∧
    alpha1 = pi1 / 2 + pi2 / 3 ∧ alpha2 = pi2 / 3 := by sorry
