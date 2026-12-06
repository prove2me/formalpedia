-- Prove2me | Theorems.hex_a4.hex_02.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_det_cont
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundH.det_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:50:01.929735+00:00
-- url     : https://prove2.me/theorems/a4020e8b-468b-5d50-b348-0b7f944f2530
-- title:
--   DBound H: det cont
-- statement:
--   The DBound H construction uses the det cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L149-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L149-L154

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ} {T : Type} [TopologicalSpace T]

theorem PositivityTheory.Rg.Sw.Glob.DBoundH.det_cont {S : Set T} {f : T → Matrix ι ι ℂ} (hf : EntC S f) :
    ContinuousOn (fun z => (f z).det) S := by sorry
