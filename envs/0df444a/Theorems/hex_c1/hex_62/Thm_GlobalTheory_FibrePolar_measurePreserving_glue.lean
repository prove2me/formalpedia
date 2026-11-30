-- Prove2me | Theorems.hex_c1.hex_62.Thm_GlobalTheory_FibrePolar_measurePreserving_glue
-- name    : GlobalTheory.FibrePolar.measurePreserving_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:23.049584+00:00
-- url     : https://prove2.me/theorems/c162d559-f9c2-41a3-b739-69facb7e15e9
-- title:
--   Fibre Polar: measure Preserving glue
-- statement:
--   The Fibre Polar construction uses the measure Preserving glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HermitianNormFibreMeasureEqPolarCoordinates.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HermitianNormFibreMeasureEqPolarCoordinates.lean#L80-L92

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibrePolar
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.FibrePolar.measurePreserving_glue (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) :
    MeasurePreserving (glue e) ((volume : Measure ℂ).prod volume) volume := by sorry
