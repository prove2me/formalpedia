-- Prove2me | Theorems.hex_97.hex_eb.Thm_GlobalTheory_card_subspaces_sup_eq_top
-- name    : GlobalTheory.card_subspaces_sup_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:33:32.618209+00:00
-- url     : https://prove2.me/theorems/97eb69f2-2841-56fa-a9fa-48d504db71be
-- title:
--   Global Theory: card subspaces sup eq top
-- statement:
--   The Global Theory construction uses the card subspaces sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardSubspacesSupEqTop.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardSubspacesSupEqTop.lean#L8-L14

import Mathlib
import Definitions.hex_5b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetModNeZeroIff
import Definitions.hex_ff.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesSupEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory

theorem GlobalTheory.card_subspaces_sup_eq_top :
    ∀ (k : Type) [Field k] [Finite k] (r t : ℕ) (R : Submodule k (Fin (r + t) → k)),
      Module.finrank k R ≤ r →
      Nat.card {U : Submodule k (Fin (r + t) → k) // Module.finrank k U = t ∧ R ⊔ U = ⊤} =
        if Module.finrank k R = r then Nat.card k ^ (r * t) else 0 := by sorry
