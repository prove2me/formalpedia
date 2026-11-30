-- Prove2me | Theorems.hex_71.hex_6d.Thm_GlobalTheory_T_compactCasimirBound_embedded_component
-- name    : GlobalTheory.T.compactCasimirBound_embedded_component
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T07:49:55.210801+00:00
-- url     : https://prove2.me/theorems/716d826c-9ca0-4057-9eb2-0413547954d7
-- title:
--   T: compact Casimir Bound embedded component
-- statement:
--   The T construction uses the compact Casimir Bound embedded component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CompactCasimirBoundEmbeddedComponentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CompactCasimirBoundEmbeddedComponentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CompactCasimirBoundEmbeddedComponent
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_50.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CompactCasimirBoundEmbeddedComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compactCasimirBound_embedded_component : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (N : Fin n → Type) [∀ s, NormedAddCommGroup (N s)] [∀ s, InnerProductSpace ℂ (N s)] (F : ∀ s, Fin n → Fin n → Module.End ℂ (N s)) (io : ∀ s, N s →ₗ[ℂ] (Fin n → M)) (pr : ∀ s, (Fin n → M) →ₗ[ℂ] N s) (c : ℝ) (s : Fin n) (y : N s), IsUnitary ε E → (∀ s, IsUnitary ε (F s)) → AlgTens ε E N F io pr → 0 ≤ c → CasKLe ε (F s) c y → ∀ d, CasKLe ε E (c + Real.sqrt n) (io s y d) := by sorry
