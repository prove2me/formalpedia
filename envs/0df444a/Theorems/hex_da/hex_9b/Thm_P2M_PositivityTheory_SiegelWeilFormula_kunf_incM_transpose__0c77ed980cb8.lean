-- Prove2me | Theorems.hex_da.hex_9b.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_transpose__0c77ed980cb8
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_transpose__0c77ed980cb8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:10:37.016917+00:00
-- url     : https://prove2.me/theorems/da9b04f1-0567-58e9-90e0-f9b1d3abba2f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kunf inc M transpose  0c77ed980cb8: P2 M Positivity Theory Siegel Weil Formula kunf inc M transpose  0c77ed980cb8
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kunf inc M transpose  0c77ed980cb8 construction uses the P2 M Positivity Theory Siegel Weil Formula kunf inc M transpose  0c77ed980cb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/IncMTranspose.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/IncMTranspose.lean#L25-L25

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_bb.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_ContinuousInFrame
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E}

theorem P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_transpose__0c77ed980cb8 {α β : Type} (A : Matrix α β E) : incM F Aᵀ = (incM F A)ᵀ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kunf».«incM_transpose'» := P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_transpose__0c77ed980cb8
