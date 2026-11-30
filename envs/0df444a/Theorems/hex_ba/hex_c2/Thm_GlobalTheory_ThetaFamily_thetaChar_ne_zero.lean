-- Prove2me | Theorems.hex_ba.hex_c2.Thm_GlobalTheory_ThetaFamily_thetaChar_ne_zero
-- name    : GlobalTheory.ThetaFamily.thetaChar_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:00:45.964752+00:00
-- url     : https://prove2.me/theorems/bac2b03b-6e67-547c-95c9-4f8dec716e46
-- title:
--   Theta Family: theta Char ne zero
-- statement:
--   The Theta Family construction uses the theta Char ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsValuesLineFibre.lean#L108-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsValuesLineFibre.lean#L108-L124

import Mathlib
import Definitions.hex_66.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HZeroPullbackFieldConstant
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsBasisOfIsField
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Theorems.hex_33.hex_dd.Thm_GlobalTheory_CanTh_thetaChar_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Matrix Topology
open GlobalTheory GlobalTheory.ThetaFamily

theorem GlobalTheory.ThetaFamily.thetaChar_ne_zero {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hp : (τ.map Complex.im).PosDef) (a b : Fin g → ℝ) :
    thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) ≠ 0 := by sorry
