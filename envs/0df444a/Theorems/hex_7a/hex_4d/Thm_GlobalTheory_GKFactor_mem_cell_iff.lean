-- Prove2me | Theorems.hex_7a.hex_4d.Thm_GlobalTheory_GKFactor_mem_cell_iff
-- name    : GlobalTheory.GKFactor.mem_cell_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:20:32.739136+00:00
-- url     : https://prove2.me/theorems/7a4d15b9-9cda-55ea-98f6-d9ae8aa79a5d
-- title:
--   GKFactor: mem cell iff
-- statement:
--   The GKFactor construction uses the mem cell iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean#L46-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean#L46-L70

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

theorem GlobalTheory.GKFactor.mem_cell_iff {w : Equiv.Perm (Fin n)} {x : GL (Fin n) k} (hx : IsWeylRep w x) (u : GL (Fin n) k) :
    u ∈ cell x ↔ u ∈ unipB k (Fin n) ∧ ∀ a b, a < b → w⁻¹ a < w⁻¹ b → (M u) a b = 0 := by sorry
