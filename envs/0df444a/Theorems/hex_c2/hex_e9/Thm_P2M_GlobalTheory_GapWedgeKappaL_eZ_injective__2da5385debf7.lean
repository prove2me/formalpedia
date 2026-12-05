-- Prove2me | Theorems.hex_c2.hex_e9.Thm_P2M_GlobalTheory_GapWedgeKappaL_eZ_injective__2da5385debf7
-- name    : P2M_GlobalTheory_GapWedgeKappaL_eZ_injective__2da5385debf7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:48.402842+00:00
-- url     : https://prove2.me/theorems/c2e906aa-7a83-50e2-969a-6f8d5fba542b
-- title:
--   P2 M Global Theory Gap Wedge Kappa L e Z injective  2da5385debf7: P2 M Global Theory Gap Wedge Kappa L e Z injective  2da5385debf7
-- statement:
--   The P2 M Global Theory Gap Wedge Kappa L e Z injective  2da5385debf7 construction uses the P2 M Global Theory Gap Wedge Kappa L e Z injective  2da5385debf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselExteriorPowerConstantBoundLargeGap.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselExteriorPowerConstantBoundLargeGap.lean#L27-L32

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_6d.hex_89.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentWeightedStatement
import Definitions.hex_b0.hex_4a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupBesselGrowthStatement
import Definitions.hex_35.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_3b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductMomentFirstLengthsLowestVectorStatement
import Definitions.hex_16.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamiliesHaveLargeGapOfNumericalHypothesesStatement
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_c9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.GapWedgeKappaL

theorem P2M_GlobalTheory_GapWedgeKappaL_eZ_injective__2da5385debf7 {n : ℕ} : Function.Injective (eZ : Finset (Fin n) → Fin n → ℤ) := by sorry

alias «GlobalTheory».«GapWedgeKappaL».«eZ_injective'» := P2M_GlobalTheory_GapWedgeKappaL_eZ_injective__2da5385debf7
