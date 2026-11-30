-- Prove2me | Theorems.hex_7d.hex_fd.Thm_GlobalTheory_UnitaryVolume_preimage_arc
-- name    : GlobalTheory.UnitaryVolume.preimage_arc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:48:28.950129+00:00
-- url     : https://prove2.me/theorems/7dfdea33-e5fd-5e33-8545-d5988f48c88e
-- title:
--   Unitary Volume: preimage arc
-- statement:
--   The Unitary Volume construction uses the preimage arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDensityAtIdentityUnitaryGroupProbability.lean#L205-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDensityAtIdentityUnitaryGroupProbability.lean#L205-L215

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptoticStatement
import Definitions.hex_8c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLawStatement
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitaryVolume
attribute [local instance] GlobalTheory.UnitaryVolume.factTwoPi

theorem GlobalTheory.UnitaryVolume.preimage_arc (r : ℝ) :
    par ⁻¹' expSet (UH (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Metric.ball 0 r) = Metric.ball 0 r := by sorry
