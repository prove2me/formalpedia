-- Prove2me | Theorems.hex_c7.hex_3f.Thm_P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_inclR__c56fac0f045c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_inclR__c56fac0f045c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:14:10.511227+00:00
-- url     : https://prove2.me/theorems/c73f2a6d-7527-5ee1-9a60-095f64324928
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kfour c A incl R  c56fac0f045c: P2 M Positivity Theory Siegel Weil Formula kfour c A incl R  c56fac0f045c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kfour c A incl R  c56fac0f045c construction uses the P2 M Positivity Theory Siegel Weil Formula kfour c A incl R  c56fac0f045c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean#L273-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean#L273-L276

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

theorem P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_inclR__c56fac0f045c (σ : E →ₐ[F] E) (x : E) :
    cA σ (inclR (F := F) (AF F) x) = inclR (F := F) (AF F) (σ x) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kfour».«cA_inclR'» := P2M_PositivityTheory_SiegelWeilFormula_kfour_cA_inclR__c56fac0f045c
