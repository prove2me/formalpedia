-- Prove2me | Theorems.hex_9e.hex_44.Thm_GlobalTheory_GKFactor_weylRep_inv_mul_diag
-- name    : GlobalTheory.GKFactor.weylRep_inv_mul_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:20:18.542582+00:00
-- url     : https://prove2.me/theorems/9e44c86c-80b2-5bc7-b857-c174e7c66a65
-- title:
--   GKFactor: weyl Rep inv mul diag
-- statement:
--   The GKFactor construction uses the weyl Rep inv mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean#L12-L16

import Mathlib
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell
open GlobalTheory GlobalTheory.GKFactor
variable {k : Type} [Field k] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)

theorem GlobalTheory.GKFactor.weylRep_inv_mul_diag {w : Equiv.Perm (Fin n)} {x : GL (Fin n) k} (hx : IsWeylRep w x) (p : Fin n) :
    (M x⁻¹) p (w p) * (M x) (w p) p = 1 := by sorry
