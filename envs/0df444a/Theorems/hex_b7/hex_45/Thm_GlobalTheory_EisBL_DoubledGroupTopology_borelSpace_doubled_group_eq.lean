-- Prove2me | Theorems.hex_b7.hex_45.Thm_GlobalTheory_EisBL_DoubledGroupTopology_borelSpace_doubled_group_eq
-- name    : GlobalTheory.EisBL.DoubledGroupTopology.borelSpace_doubled_group_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:42:11.371404+00:00
-- url     : https://prove2.me/theorems/b745a45c-ef08-51b0-9165-0bb397a81211
-- title:
--   Doubled Group Topology: borel Space doubled group eq
-- statement:
--   The Doubled Group Topology construction uses the borel Space doubled group eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/IsHaarMeasureDoubledGroup.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/IsHaarMeasureDoubledGroup.lean#L13-L13

import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Definitions.hex_e1.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_UnitsBorelSpace_BorelSpaceDoubledGroup
import Definitions.hex_ef.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_IsHaarMeasureDoubledGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.EisBL GlobalTheory.EisBL.DoubledGroupTopology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EisBL.DoubledGroupTopology.borelSpace_doubled_group_eq (σ : E →ₐ[F] E) {n : ℕ} (Y : Spc F E n) : BorelSpace (G2 σ Y) := by sorry
