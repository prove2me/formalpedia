-- Prove2me | Theorems.hex_8a.hex_b3.Thm_GlobalTheory_DecTransport_decLow_of_decGap
-- name    : GlobalTheory.DecTransport.decLow_of_decGap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:46:28.709051+00:00
-- url     : https://prove2.me/theorems/8ab35333-29d0-507a-a41f-aa8178bb1ccc
-- title:
--   Dec Transport: dec Low of dec Gap
-- statement:
--   The Dec Transport construction uses the dec Low of dec Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DecLowAndKFinDecayOfGapOfDecAll.lean#L64-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DecLowAndKFinDecayOfGapOfDecAll.lean#L64-L152

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_f8.hex_8f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_KFinDecayOfDecInf
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayInputsOfDecAll
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtBoundAndFarBoundAndDecGap
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_f9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndKFinDecayOfGapOfDecAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecTransport
open Matrix Finset GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.SideNormalisedGap Formalism.FourierDecayAlt.B
open scoped InnerProductSpace

theorem GlobalTheory.DecTransport.decLow_of_decGap (hA : GlobalTheory.DSId.DecGap) : Formalism.FourierDecayAlt.ThreeDimData.DecLow := by sorry
