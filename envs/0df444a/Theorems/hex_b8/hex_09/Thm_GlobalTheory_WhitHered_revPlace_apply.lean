-- Prove2me | Theorems.hex_b8.hex_09.Thm_GlobalTheory_WhitHered_revPlace_apply
-- name    : GlobalTheory.WhitHered.revPlace_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:21.881225+00:00
-- url     : https://prove2.me/theorems/b809b3d9-d5b5-58f1-845b-b6bface2cbff
-- title:
--   Whit Hered: rev Place apply
-- statement:
--   The Whit Hered construction uses the rev Place apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean#L20-L23

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.WhitHered
variable {N c : ℕ} (m : Fin c → ℕ) (hN : ∑ a, m a = N)

theorem GlobalTheory.WhitHered.revPlace_apply (b : Fin c) (j : Fin (m (Fin.revPerm b))) :
    revPlace m hN (stdBlocks (fun b => m (Fin.revPerm b)) (sum_rev_eq m hN) ⟨b, j⟩) = stdBlocks m hN ⟨Fin.revPerm b, j⟩ := by sorry
