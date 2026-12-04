-- Prove2me | Theorems.hex_7c.hex_7f.Thm_GlobalTheory_T_adicIntegersCharacterDualIndex_eq_residue_card_zpow
-- name    : GlobalTheory.T.adicIntegersCharacterDualIndex_eq_residue_card_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:00:56.09267+00:00
-- url     : https://prove2.me/theorems/7c7f51cc-cec4-55be-95cc-bb17a35e2241
-- title:
--   T: adic Integers Character Dual Index eq residue card zpow
-- statement:
--   The T construction uses the adic Integers Character Dual Index eq residue card zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdicIntegersCharacterDualIndexEqResidueCardZpowStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdicIntegersCharacterDualIndexEqResidueCardZpowStatement.lean#L13-L14

import Mathlib
import Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdicIntegersCharacterDualIndexEqResidueCardZpow
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_65.hex_21.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdicIntegersCharacterDualIndexEqResidueCardZpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adicIntegersCharacterDualIndex_eq_residue_card_zpow : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (c : ℤ), (∀ t : Fv F v, (∀ s ∈ v.adicCompletionIntegers F, psiV F ψ v (t * s) = 1) ↔ Valued.v t ≤ WithZero.exp c) → LocalAdditiveCharacterDual.nIdx F ψ v = (PlaceSplittingTypes.resCard F v : ℝ) ^ c := by sorry
