-- Prove2me | Theorems.hex_cd.hex_ad.Thm_SiegelEisensteinSeries_BRoad_isGrowForm_evAt
-- name    : SiegelEisensteinSeries.BRoad.isGrowForm_evAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:04.912373+00:00
-- url     : https://prove2.me/theorems/cdad88ce-5ff6-59b9-bbeb-4f9a72aa574f
-- title:
--   BRoad: is Grow Form ev At
-- statement:
--   The BRoad construction uses the is Grow Form ev At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/SiegelGrowthForms/IsGrowFormEvAt.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/SiegelGrowthForms/IsGrowFormEvAt.lean#L22-L26

import Definitions.hex_cf.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_SiegelGrowthForms_SiegelMult
import Definitions.hex_85.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHalfHoldsStatement
import Mathlib
import Definitions.hex_3d.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorisationHolomorphic
import Definitions.hex_46.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_SiegelGrowthForms_IsGrowFormEvAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SiegelEisensteinSeries SiegelEisensteinSeries.BRoad
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl

theorem SiegelEisensteinSeries.BRoad.isGrowForm_evAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n : ℕ} {Y : Spc F E n} (x : G2 σ Y) : IsGrowForm (evAt x) := by sorry
