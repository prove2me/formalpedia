-- Prove2me | Theorems.hex_d9.hex_92.Thm_P2M_PositivityTheory_SiegelWeilFormula_SD_incM_mul__a88441c8229b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SD_incM_mul__a88441c8229b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:48:46.376508+00:00
-- url     : https://prove2.me/theorems/d9924f60-ee8a-5c26-be7e-2a9d21c17745
-- title:
--   P2 M Positivity Theory Siegel Weil Formula SD inc M mul  a88441c8229b: P2 M Positivity Theory Siegel Weil Formula SD inc M mul  a88441c8229b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula SD inc M mul  a88441c8229b construction uses the P2 M Positivity Theory Siegel Weil Formula SD inc M mul  a88441c8229b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/MatrixRepMul.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/MatrixRepMul.lean#L18-L20

import Definitions.hex_c9.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_IsLocOpOfOk
import Definitions.hex_b2.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_MatrixRepMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : SD σ)

theorem P2M_PositivityTheory_SiegelWeilFormula_SD_incM_mul__a88441c8229b {p : Type} [Fintype p] (M N : Matrix p p E) : incM F (M * N) = incM F M * incM F N := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SD».«incM_mul'» := P2M_PositivityTheory_SiegelWeilFormula_SD_incM_mul__a88441c8229b
