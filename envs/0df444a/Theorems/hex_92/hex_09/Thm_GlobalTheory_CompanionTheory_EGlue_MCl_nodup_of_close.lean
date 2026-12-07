-- Prove2me | Theorems.hex_92.hex_09.Thm_GlobalTheory_CompanionTheory_EGlue_MCl_nodup_of_close
-- name    : GlobalTheory.CompanionTheory.EGlue.MCl.nodup_of_close
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:32:53.148876+00:00
-- url     : https://prove2.me/theorems/92093057-94be-563c-b920-5b3170ed0e3f
-- title:
--   MCl: nodup of close
-- statement:
--   The MCl construction uses the nodup of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdClose.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdClose.lean#L9-L28

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_3f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CompanionTheory.EGlue PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.MCl

theorem GlobalTheory.CompanionTheory.EGlue.MCl.nodup_of_close {ε : ℝ} (hε : ε < 1 / 4) {m n : Multiset ℂ}
    (h : Multiset.Rel (fun x y : ℂ => ‖x - y‖ ≤ ε) m n) (hg : GapM n) : m.Nodup := by sorry
