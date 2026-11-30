-- Prove2me | Theorems.hex_bb.hex_be.Thm_GlobalTheory_Core_Rk_ramBig_of_ramShare
-- name    : GlobalTheory.Core.Rk.ramBig_of_ramShare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:21:06.085617+00:00
-- url     : https://prove2.me/theorems/bbbe0d44-717b-581c-8065-ee87a150fd04
-- title:
--   Rk: ram Big of ram Share
-- statement:
--   The Rk construction uses the ram Big of ram Share property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RamBigOfRamShare.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RamBigOfRamShare.lean#L7-L32

import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamBigOfRamShare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.Core.Rk
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk

theorem GlobalTheory.Core.Rk.ramBig_of_ramShare : ∀ (D : D7) (u : D.what₂.Word), RamShare D u → 0 < d0 D u → 2 < (D.mem u).A.T →
    RamBig D u ((D.R.f : ℝ) / (((D.mem u).A.T : ℝ) - 1)) := by sorry
