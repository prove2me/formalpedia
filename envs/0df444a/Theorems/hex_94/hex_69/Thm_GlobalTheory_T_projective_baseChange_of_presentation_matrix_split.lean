-- Prove2me | Theorems.hex_94.hex_69.Thm_GlobalTheory_T_projective_baseChange_of_presentation_matrix_split
-- name    : GlobalTheory.T.projective_baseChange_of_presentation_matrix_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:06.257012+00:00
-- url     : https://prove2.me/theorems/9469d7ba-5c90-4ac2-9d5a-a3115633fe37
-- title:
--   T: projective base Change of presentation matrix split
-- statement:
--   The T construction uses the projective base Change of presentation matrix split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeOfPresentationMatrixSplitStatement.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeOfPresentationMatrixSplitStatement.lean#L6-L13

import Mathlib
import Definitions.hex_f7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplit
import Mathlib
import Definitions.hex_7f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.projective_baseChange_of_presentation_matrix_split : ∀ (R B M : Type) [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M]
    [Module R M] (n m : ℕ) (π : (Fin n → R) →ₗ[R] M), Function.Surjective π →
    ∀ (r : Fin m → Fin n → R), Submodule.span R (Set.range r) = LinearMap.ker π →
    ∀ (v : Fin n → Fin n → B) (w : Fin n → Fin m → B),
    (∀ b l, ∑ a, algebraMap R B (r b a) * v a l = 0) →
    (∀ a l, v a l = (if a = l then 1 else 0) + ∑ b, w a b * algebraMap R B (r b l)) →
    Module.Projective B (B ⊗[R] M) := by sorry
