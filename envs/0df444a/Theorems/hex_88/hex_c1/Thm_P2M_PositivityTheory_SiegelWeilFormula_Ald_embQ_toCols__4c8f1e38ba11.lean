-- Prove2me | Theorems.hex_88.hex_c1.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__4c8f1e38ba11
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__4c8f1e38ba11
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:55:50.349008+00:00
-- url     : https://prove2.me/theorems/88c12be4-84d0-5b76-b3fe-4a2b166862e9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  4c8f1e38ba11: P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  4c8f1e38ba11
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  4c8f1e38ba11 construction uses the P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  4c8f1e38ba11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartA.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartA.lean#L63-L78

import Definitions.hex_63.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartFacts
import Definitions.hex_7d.hex_98.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_UnitaryConjIff
import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__4c8f1e38ba11 {m n N : ℕ} (h : n + 1 = N) (Q : Matrix (Fin m) (Fin n ⊕ Fin n) (AE F E)) :
    (embQ h Q).toCols₂ = ext0 h Q.toCols₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«embQ_toCols₂» := P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__4c8f1e38ba11
