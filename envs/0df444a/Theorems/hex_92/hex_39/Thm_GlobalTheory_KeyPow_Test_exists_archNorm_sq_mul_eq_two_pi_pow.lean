-- Prove2me | Theorems.hex_92.hex_39.Thm_GlobalTheory_KeyPow_Test_exists_archNorm_sq_mul_eq_two_pi_pow
-- name    : GlobalTheory.KeyPow.Test.exists_archNorm_sq_mul_eq_two_pi_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:43.695132+00:00
-- url     : https://prove2.me/theorems/92392e8e-3ace-5c88-af78-f05104764a97
-- title:
--   Test: exists arch Norm sq mul eq two pi pow
-- statement:
--   The Test construction uses the exists arch Norm sq mul eq two pi pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/IsLocalModelOfIntegral.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/IsLocalModelOfIntegral.lean#L134-L150

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test

theorem GlobalTheory.KeyPow.Test.exists_archNorm_sq_mul_eq_two_pi_pow (H : TorusAlgebraic) (hU : ThetaUnifAV) (h : KeyFormulaPow) (g : ℕ) (hg : 1 ≤ g) :
    ∃ (x : KeyIn ℂ) (nth nη : ℝ), x.P.g = g ∧ IsArchNorm x nth nη ∧ nth ^ 2 * nη = (2 * Real.pi) ^ g := by sorry
