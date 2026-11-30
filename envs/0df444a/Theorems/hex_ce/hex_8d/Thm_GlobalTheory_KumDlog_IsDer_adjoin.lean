-- Prove2me | Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin
-- name    : GlobalTheory.KumDlog.IsDer.adjoin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:59:17.205582+00:00
-- url     : https://prove2.me/theorems/ce8d6c8f-517f-46dd-ad9c-079a2b7ad06b
-- title:
--   Is Der: adjoin
-- statement:
--   The Is Der construction uses the adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L216-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L216-L228

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.KumDlog.IsDer.adjoin {S : Subalgebra (O0 p) Ω} {D : Ω → Ω} (h : IsDer S D)
    (hS : ∀ x ∈ S, IsInt p x) {t : Set Ω} (ht : t ⊆ S) (h0 : ∀ x ∈ t, IsInt p (D x)) :
    ∀ x ∈ Algebra.adjoin (O0 p) t, IsInt p (D x) := by sorry
