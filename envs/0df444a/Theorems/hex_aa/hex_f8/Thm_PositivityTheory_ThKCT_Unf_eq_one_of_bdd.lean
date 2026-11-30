-- Prove2me | Theorems.hex_aa.hex_f8.Thm_PositivityTheory_ThKCT_Unf_eq_one_of_bdd
-- name    : PositivityTheory.ThKCT.Unf.eq_one_of_bdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:55:23.653051+00:00
-- url     : https://prove2.me/theorems/aaf8ec1d-5983-58d1-9a04-190bc2c89647
-- title:
--   Unf: eq one of bdd
-- statement:
--   The Unf construction uses the eq one of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfMod.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfMod.lean#L60-L66

import Definitions.hex_43.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ModulusCharacterUnitActionProductStatement
import Definitions.hex_bf.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitsDecompositionFlowCompactStatement
import Definitions.hex_10.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsRealFlowAdelicUnitsStatement
import Definitions.hex_e0.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalTuplesDiscreteCocompactAdelicStatement
import Definitions.hex_a3.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdeleRingCocompactDiscreteNumberFieldStatement
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d8.hex_ea.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.Doubling (absE)
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf

theorem PositivityTheory.ThKCT.Unf.eq_one_of_bdd {T : Type} [Group T] (φ : T →* ℝ≥0) {b : ℝ≥0} (h : ∀ t, φ t ≤ b) (t : T) : φ t = 1 := by sorry
