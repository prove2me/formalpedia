-- Prove2me | Theorems.hex_ca.hex_b2.Thm_GlobalTheory_trace_eq_of_agree_on_index_two_of_no_twisted_intertwiner
-- name    : GlobalTheory.trace_eq_of_agree_on_index_two_of_no_twisted_intertwiner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:13:57.600678+00:00
-- url     : https://prove2.me/theorems/cab27fcf-372b-52fc-b2c7-9eaa72700e21
-- title:
--   Global Theory: trace eq of agree on index two of no twisted intertwiner
-- statement:
--   The Global Theory construction uses the trace eq of agree on index two of no twisted intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntertwinerZeroOfQuadraticTwists.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntertwinerZeroOfQuadraticTwists.lean#L9-L48

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_aa.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedIntertwinerDecompOfQuadraticKernelStatement
import Definitions.hex_1b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEqStatement
import Definitions.hex_10.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntertwinerZeroOfQuadraticTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.trace_eq_of_agree_on_index_two_of_no_twisted_intertwiner : ∀ (Γ k : Type) [Group Γ] [Field k] [CharZero k] (n : ℕ) (ρ₀ ρ ρ' : Γ →* GL (Fin n) k) (η₀ χ₁ χ₂ : Γ →* ℤˣ), (∀ g, η₀ g = 1 → ρ g = ρ₀ g) → (∀ g, η₀ g = 1 → ρ' g = ρ₀ g) → IsSSRep ρ → IsSSRep ρ' → (∀ c : Γ →* ℤˣ, (c = χ₁ ∨ c = χ₂ ∨ c = χ₁ * χ₂ ∨ c = χ₁ * η₀ ∨ c = χ₂ * η₀ ∨ c = χ₁ * χ₂ * η₀) → ∀ X : Matrix (Fin n) (Fin n) k, (∀ g, ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X = ((c g : ℤ) : k) • (X * ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) → X = 0) → (∀ g, χ₁ g = 1 → χ₂ g = 1 → ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((ρ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace) → ∀ g, ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((ρ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace := by sorry
