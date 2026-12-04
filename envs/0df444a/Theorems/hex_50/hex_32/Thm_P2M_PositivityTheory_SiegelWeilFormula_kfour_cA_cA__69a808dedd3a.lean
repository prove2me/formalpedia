-- Prove2me | Theorems.hex_50.hex_32.Thm_P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_cA__69a808dedd3a
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_cA__69a808dedd3a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:13:50.301486+00:00
-- url     : https://prove2.me/theorems/50320585-e8bb-57ac-835b-b512d0be368c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kfour c A c A  69a808dedd3a: P2 M Positivity Theory Siegel Weil Formula kfour c A c A  69a808dedd3a
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kfour c A c A  69a808dedd3a construction uses the P2 M Positivity Theory Siegel Weil Formula kfour c A c A  69a808dedd3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean#L279-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean#L279-L286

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
omit [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_cA__69a808dedd3a (σ : E →ₐ[F] E) (hσ : ∀ a, σ (σ a) = a) (z : AE F E) : cA σ (cA σ z) = z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kfour».«cA_cA'» := P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_cA__69a808dedd3a
