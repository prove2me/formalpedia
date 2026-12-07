-- Prove2me | Theorems.hex_4f.hex_1f.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_l__9a8b98372007
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_l__9a8b98372007
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:56:45.908628+00:00
-- url     : https://prove2.me/theorems/4f1f14e1-a986-5e46-a526-6a4a90ad2599
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald cancel l  9a8b98372007: P2 M Positivity Theory Siegel Weil Formula Ald cancel l  9a8b98372007
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald cancel l  9a8b98372007 construction uses the P2 M Positivity Theory Siegel Weil Formula Ald cancel l  9a8b98372007 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelC.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelC.lean#L19-L21

import Definitions.hex_4a.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelB
import Definitions.hex_ae.hex_7a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelC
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

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_l__9a8b98372007 {ι κ : Type} [Fintype ι] [DecidableEq ι] (b : GL ι E) (X : Matrix ι κ (AE F E)) :
    incM F b.1 * (incM F (b⁻¹).1 * X) = X := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«cancel_l'» := P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_l__9a8b98372007
