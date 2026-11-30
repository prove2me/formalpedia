-- Prove2me | Theorems.hex_58.hex_b4.Thm_GlobalTheory_T_exists_rep_agreeing_on_kernels
-- name    : GlobalTheory.T.exists_rep_agreeing_on_kernels
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:27.774334+00:00
-- url     : https://prove2.me/theorems/58b422e5-7753-45d1-bf32-a1e1ef730474
-- title:
--   T: exists rep agreeing on kernels
-- statement:
--   The T construction uses the exists rep agreeing on kernels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsRepPatchTwistStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsRepPatchTwistStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwist
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_5f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rep_agreeing_on_kernels : ∀ (Γ k : Type) [Group Γ] [Field k] (n : ℕ) (ρ₀ ρ' : Γ →* GL (Fin n) k) (η₀ η : Γ →* ℤˣ) (P : GL (Fin n) k) (s : Γ), η₀ s = 1 → η s = -1 → (∀ g, η₀ g = 1 → η g = 1 → ρ' g = P⁻¹ * ρ₀ g * P) → (∀ Y : Matrix (Fin n) (Fin n) k, (∀ g, η₀ g = 1 → η g = 1 → ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * Y = Y * ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) → ((ρ₀ s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * Y = Y * ((ρ₀ s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) → ∃ ρ : Γ →* GL (Fin n) k, (∀ g, η₀ g = 1 → ρ g = ρ₀ g) ∧ ∀ g, η g = 1 → ρ g = P * ρ' g * P⁻¹ := by sorry
