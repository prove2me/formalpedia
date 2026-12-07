-- Prove2me | Theorems.hex_49.hex_1b.Thm_GlobalTheory_WhitHered_longW_apply
-- name    : GlobalTheory.WhitHered.longW_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:22:33.124439+00:00
-- url     : https://prove2.me/theorems/491bfb6f-5ae6-50bd-b1d2-bd36c74d8e54
-- title:
--   Whit Hered: long W apply
-- statement:
--   The Whit Hered construction uses the long W apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean#L29-L35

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
variable (k : Type) [Field k]

theorem GlobalTheory.WhitHered.longW_apply (i j : Fin N) :
    ((longW m hN k : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j = if i = revPlace m hN j then 1 else 0 := by sorry
