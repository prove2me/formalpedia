-- Prove2me | Theorems.hex_74.hex_50.Thm_GlobalTheory_T_scalar_rep_commute_and_annihilate
-- name    : GlobalTheory.T.scalar_rep_commute_and_annihilate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:25.843385+00:00
-- url     : https://prove2.me/theorems/74503e2e-70af-43df-a0a5-205ce4b6d9fb
-- title:
--   T: scalar rep commute and annihilate
-- statement:
--   The T construction uses the scalar rep commute and annihilate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarRepCommuteAndAnnihilateStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarRepCommuteAndAnnihilateStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilate
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_d0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scalar_rep_commute_and_annihilate : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (R : Type) [CommRing R] [Algebra R Λ] (φ : R →+* O) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (∀ c : R, ρ (algebraMap R Λ c) = φ c • (1 : Matrix (Fin h) (Fin h) O)) → (∀ a b : Λ, Commute (Matrix.toLin' ((ρ a).map (algebraMap O C))) (Matrix.toLin' ((ρ b).map (algebraMap O C)))) ∧ ∀ (a : Λ) (f : Polynomial R), Polynomial.aeval a f = 0 → Polynomial.aeval (Matrix.toLin' ((ρ a).map (algebraMap O C))) (f.map ((algebraMap O C).comp φ)) = 0 := by sorry
