-- Prove2me | Theorems.hex_9a.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_kfour_sigma_sigma_of_good
-- name    : PositivityTheory.SiegelWeilFormula.kfour.sigma_sigma_of_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:13:50.559261+00:00
-- url     : https://prove2.me/theorems/9ac190c2-3230-547c-b7bf-e5019e8b94b5
-- title:
--   kfour: sigma sigma of good
-- statement:
--   The kfour construction uses the sigma sigma of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean#L365-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean#L365-L369

import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.kfour.sigma_sigma_of_good {B : Base F E} (hB : B.IsGood σ) (a : E) : σ (σ a) = a := by sorry
