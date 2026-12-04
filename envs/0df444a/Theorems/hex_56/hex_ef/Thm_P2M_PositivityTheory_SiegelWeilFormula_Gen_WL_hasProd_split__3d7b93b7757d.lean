-- Prove2me | Theorems.hex_56.hex_ef.Thm_P2M_PositivityTheory_SiegelWeilFormula_Gen_WL_hasProd_split__3d7b93b7757d
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Gen_WL_hasProd_split__3d7b93b7757d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:28:58.458494+00:00
-- url     : https://prove2.me/theorems/56ef66e7-10ed-5e4e-8a47-1412c1188e34
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Gen WL has Prod split  3d7b93b7757d: P2 M Positivity Theory Siegel Weil Formula Gen WL has Prod split  3d7b93b7757d
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Gen WL has Prod split  3d7b93b7757d construction uses the P2 M Positivity Theory Siegel Weil Formula Gen WL has Prod split  3d7b93b7757d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerLowRank/AnalyticAtUpdateZero.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerLowRank/AnalyticAtUpdateZero.lean#L107-L109

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
import Definitions.hex_13.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerLowRank_AnalyticAtUpdateZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WL
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix Topology

theorem P2M_PositivityTheory_SiegelWeilFormula_Gen_WL_hasProd_split__3d7b93b7757d {α : Type} (f : α → ℂ) (S : Finset α) (D : ℂ)
    (h : HasProd (fun v : {v // v ∉ S} => f v) D) : HasProd f ((∏ v ∈ S, f v) * D) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Gen».«WL».«hasProd_split'» := P2M_PositivityTheory_SiegelWeilFormula_Gen_WL_hasProd_split__3d7b93b7757d
