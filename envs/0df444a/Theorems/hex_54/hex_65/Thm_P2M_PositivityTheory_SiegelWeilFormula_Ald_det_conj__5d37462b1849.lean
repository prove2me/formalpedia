-- Prove2me | Theorems.hex_54.hex_65.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_det_conj__5d37462b1849
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_det_conj__5d37462b1849
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:57:21.915484+00:00
-- url     : https://prove2.me/theorems/5465ee17-89ea-5cfe-aa97-bc792fa64b23
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald det conj  5d37462b1849: P2 M Positivity Theory Siegel Weil Formula Ald det conj  5d37462b1849
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald det conj  5d37462b1849 construction uses the P2 M Positivity Theory Siegel Weil Formula Ald det conj  5d37462b1849 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelC.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelC.lean#L47-L49

import Definitions.hex_4a.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelB
import Definitions.hex_ae.hex_7a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelC
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_det_conj__5d37462b1849 {ι : Type} [Fintype ι] [DecidableEq ι] (t : GL ι E) (X : Matrix ι ι (AE F E)) :
    (incM F (t⁻¹).1 * X * incM F t.1).det = X.det := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«det_conj'» := P2M_PositivityTheory_SiegelWeilFormula_Ald_det_conj__5d37462b1849
