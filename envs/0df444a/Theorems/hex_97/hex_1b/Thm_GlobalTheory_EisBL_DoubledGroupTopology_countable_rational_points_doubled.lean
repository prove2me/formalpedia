-- Prove2me | Theorems.hex_97.hex_1b.Thm_GlobalTheory_EisBL_DoubledGroupTopology_countable_rational_points_doubled
-- name    : GlobalTheory.EisBL.DoubledGroupTopology.countable_rational_points_doubled
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:46:52.54241+00:00
-- url     : https://prove2.me/theorems/971bae0e-d4d8-53d5-b50c-e37eac3c5475
-- title:
--   Doubled Group Topology: countable rational points doubled
-- statement:
--   The Doubled Group Topology construction uses the countable rational points doubled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/CountableRationalPointsDoubled.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/G2HaarMeasure/CountableRationalPointsDoubled.lean#L55-L66

import Definitions.hex_2a.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_AdelicHomeomorphisms_IsTopologicalGroupG2
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscrete
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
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
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.EisBL GlobalTheory.EisBL.DoubledGroupTopology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.EisBL.DoubledGroupTopology.countable_rational_points_doubled (σ : E →ₐ[F] E) {n : ℕ} (Y : Spc F E n) : Countable (rat2 σ Y) := by sorry
