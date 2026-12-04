-- Prove2me | Theorems.hex_51.hex_34.Thm_GlobalTheory_EisBL_DoubledUnipotentRadical_cA_inclR
-- name    : GlobalTheory.EisBL.DoubledUnipotentRadical.cA_inclR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:38:41.601305+00:00
-- url     : https://prove2.me/theorems/51349497-a540-5b6d-bb6c-0ae2cfa580c9
-- title:
--   Doubled Unipotent Radical: c A incl R
-- statement:
--   The Doubled Unipotent Radical construction uses the c A incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/UnipotentLeDiagonalStabiliser.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/UnipotentLeDiagonalStabiliser.lean#L62-L65

import Definitions.hex_ef.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_IsHaarMeasureDoubledGroup
import Definitions.hex_e3.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_PhiEqZeroIff
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.EisBL.NilAlg
open GlobalTheory GlobalTheory.EisBL GlobalTheory.EisBL.DoubledUnipotentRadical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.EisBL.DoubledUnipotentRadical.cA_inclR (σ : E →ₐ[F] E) (x : E) :
    cA σ (inclR (F := F) (AF F) x) = inclR (F := F) (AF F) (σ x) := by sorry
