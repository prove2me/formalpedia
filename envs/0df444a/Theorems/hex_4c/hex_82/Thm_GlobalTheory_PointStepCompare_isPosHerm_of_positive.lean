-- Prove2me | Theorems.hex_4c.hex_82.Thm_GlobalTheory_PointStepCompare_isPosHerm_of_positive
-- name    : GlobalTheory.PointStepCompare.isPosHerm_of_positive
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:17:46.332221+00:00
-- url     : https://prove2.me/theorems/4c82b733-3c00-5273-b53d-439b14d85108
-- title:
--   Point Step Compare: is Pos Herm of positive
-- statement:
--   The Point Step Compare construction uses the is Pos Herm of positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsPosHermOfPositive.lean#L193-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsPosHermOfPositive.lean#L193-L211

import Mathlib
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SpansOverField
import Definitions.hex_58.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedHermitianSpace
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPosOfTensorPos
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPosHermOfPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointStepCompare
open NumberField IsLocalRing ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.PairingFromOuterAgreement
open GlobalTheory.IndefiniteRowSideFullHecke.BalancedHermitianSpace (Bil leastExponent IsIntegralFn IsPositiveFn IsBalancedSpace evalSum)
variable (E : Type) [Field E] [NumberField E]
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
variable [IsCMField E]
variable {S : Submodule ℝ (Bil X)}

theorem GlobalTheory.PointStepCompare.isPosHerm_of_positive (hS : IsBalancedSpace E S) {n : ℕ} {x x' : Fin n → X}
    (h : ∀ γ : S, (∀ a, 0 ≤ (γ : Bil X) a a) → γ ≠ 0 → 0 < ∑ i, (γ : Bil X) (x i) (x' i)) :
    IsPosHerm E (outer E (Fin.append x x') (Fin.append x' x)) := by sorry
