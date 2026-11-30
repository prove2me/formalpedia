-- Prove2me | Theorems.hex_d8.hex_09.Thm_GlobalTheory_T_compressedWords_glWordJetRelations_of_no_types
-- name    : GlobalTheory.T.compressedWords_glWordJetRelations_of_no_types
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:29.483836+00:00
-- url     : https://prove2.me/theorems/d8090918-129e-5d97-8d01-394cfed558f1
-- title:
--   T: compressed Words gl Word Jet Relations of no types
-- statement:
--   The T construction uses the compressed Words gl Word Jet Relations of no types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompressedWordsGlWordJetRelationsOfNoTypesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompressedWordsGlWordJetRelationsOfNoTypesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompressedWordsGlWordJetRelationsOfNoTypes
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompressedWordsGlWordJetRelationsOfNoTypesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compressedWords_glWordJetRelations_of_no_types : ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (Λ : Fin n → ℝ) (u : V) (j : W →ₗᵢ[ℂ] V), LowData ε E Λ u j → (∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ x : V, KHighest ε E (Λ - root a b) x → x = 0) → JetRel ε E Λ u j (modJet E j) := by sorry
