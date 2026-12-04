-- Prove2me | Theorems.hex_c4.hex_3f.Thm_GlobalTheory_ThA_BpDict_aT_one
-- name    : GlobalTheory.ThA.BpDict.aT_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:04:02.612825+00:00
-- url     : https://prove2.me/theorems/c43f99b6-f8b1-5588-b18c-c92fc843b7d9
-- title:
--   Bp Dict: a T one
-- statement:
--   The Bp Dict construction uses the a T one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardBesselScaleBound.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardBesselScaleBound.lean#L99-L104

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSq
import Definitions.hex_a9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselEnergyNormalisedFrameChangeStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVectorStatement
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_91.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBesselScaleBound
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_ThA_TorusJac_aT_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.BpDict

theorem GlobalTheory.ThA.BpDict.aT_one (k r : ℕ) : aT k r 1 = 1 := by sorry
