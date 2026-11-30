-- Prove2me | Theorems.hex_8c.hex_7e.Thm_GlobalTheory_DoubleBlock_exists_emb
-- name    : GlobalTheory.DoubleBlock.exists_emb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:52:13.093347+00:00
-- url     : https://prove2.me/theorems/8c7e55a1-410c-4d8a-9946-12e0defee738
-- title:
--   Double Block: exists emb
-- statement:
--   The Double Block construction uses the exists emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjDoubleBlockOfIsoSubspaces.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjDoubleBlockOfIsoSubspaces.lean#L11-L44

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjDoubleBlockOfIsoSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DoubleBlock
open Matrix
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.DoubleBlock.exists_emb (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k)) (hW : IsInv ρ W) :
    ∃ (σ : Γ →* GL (Fin (Module.finrank k W)) k) (φ : (Fin (Module.finrank k W) → k) ≃ₗ[k] W),
      ∀ g x, (φ ((σ g : Matrix _ _ k) *ᵥ x) : Fin a → k) = (ρ g : Matrix _ _ k) *ᵥ (φ x : Fin a → k) := by sorry
