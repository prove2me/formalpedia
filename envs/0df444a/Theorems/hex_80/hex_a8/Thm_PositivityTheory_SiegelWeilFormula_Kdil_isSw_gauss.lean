-- Prove2me | Theorems.hex_80.hex_a8.Thm_PositivityTheory_SiegelWeilFormula_Kdil_isSw_gauss
-- name    : PositivityTheory.SiegelWeilFormula.Kdil.isSw_gauss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:20:52.28313+00:00
-- url     : https://prove2.me/theorems/80a80dcd-52e2-5719-b229-c60f9b6d68fd
-- title:
--   Kdil: is Sw gauss
-- statement:
--   The Kdil construction uses the is Sw gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/SplitDomOf.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/SplitDomOf.lean#L15-L19

import Definitions.hex_94.hex_09.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_ThetaPtOf
import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_d1.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_SplitDomOf
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq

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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil

theorem PositivityTheory.SiegelWeilFormula.Kdil.isSw_gauss {m n : ℕ} {δ : ℝ} (hδ : 0 < δ) : IsSw (fun u : Fin m → Fin n → ℂ => (Real.exp (-δ * sq u) : ℂ)) := by sorry
