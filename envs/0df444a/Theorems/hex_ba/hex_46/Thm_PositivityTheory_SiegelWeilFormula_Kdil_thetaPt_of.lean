-- Prove2me | Theorems.hex_ba.hex_46.Thm_PositivityTheory_SiegelWeilFormula_Kdil_thetaPt_of
-- name    : PositivityTheory.SiegelWeilFormula.Kdil.thetaPt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:01:38.772208+00:00
-- url     : https://prove2.me/theorems/ba464841-eb8c-5467-8ce9-b7951b5bad85
-- title:
--   Kdil: theta Pt of
-- statement:
--   The Kdil construction uses the theta Pt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/ThetaPtOf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/ThetaPtOf.lean#L20-L26

import Definitions.hex_df.hex_37.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDerBig
import Definitions.hex_94.hex_09.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_ThetaPtOf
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

theorem PositivityTheory.SiegelWeilFormula.Kdil.thetaPt_of (hT : TAll) : ThetaPt := by sorry
