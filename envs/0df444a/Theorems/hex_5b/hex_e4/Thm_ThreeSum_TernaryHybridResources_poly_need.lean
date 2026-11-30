-- Prove2me | Theorems.hex_5b.hex_e4.Thm_ThreeSum_TernaryHybridResources_poly_need
-- name    : ThreeSum.TernaryHybridResources.poly_need
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:17:44.505078+00:00
-- url     : https://prove2.me/theorems/5be4afb6-0e28-4f0d-bbd1-a0fb833a37f3
-- title:
--   Ternary Hybrid Resources: poly need
-- statement:
--   The Ternary Hybrid Resources construction uses the poly need property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryHybridResources.lean#L141-L166
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryHybridResources.lean#L141-L166

import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_e1.hex_8d.Def_Submission_ThreeSum_LightBruteThreeSum
import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_6b.hex_bc.Def_Submission_ThreeSum_TernaryHybridResources
import Definitions.hex_8b.hex_34.Def_WeightedCache3SUM_Alias_6a1084014ed2fa0e

set_option autoImplicit false
open ThreeSum ThreeSum.TernaryHybridResources
open Light StageBounds ArithmeticStageBounds
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
variable (fastNeed : ℕ → ℕ → Light.Need)
noncomputable section

theorem ThreeSum.TernaryHybridResources.poly_need (hf : Light.PolyNeed fastNeed) (κ cutoff : ℕ) : Light.PolyNeed (need fastNeed κ cutoff) := by sorry
