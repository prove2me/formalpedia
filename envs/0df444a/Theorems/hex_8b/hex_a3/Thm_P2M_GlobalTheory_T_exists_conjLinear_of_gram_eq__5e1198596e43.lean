-- Prove2me | Theorems.hex_8b.hex_a3.Thm_P2M_GlobalTheory_T_exists_conjLinear_of_gram_eq__5e1198596e43
-- name    : P2M_GlobalTheory_T_exists_conjLinear_of_gram_eq__5e1198596e43
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:06.8032+00:00
-- url     : https://prove2.me/theorems/8ba35169-3433-56d0-a32a-04b2c10cf403
-- title:
--   P2 M Global Theory T exists conj Linear of gram eq  5e1198596e43: P2 M Global Theory T exists conj Linear of gram eq  5e1198596e43
-- statement:
--   The P2 M Global Theory T exists conj Linear of gram eq  5e1198596e43 construction uses the P2 M Global Theory T exists conj Linear of gram eq  5e1198596e43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearOfGramEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearOfGramEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearOfGramEq
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearOfGramEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_conjLinear_of_gram_eq__5e1198596e43 : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (M : Type) [AddCommGroup M] [Module ℂ M] (N : M → M → ℂ) (I : Type) (a : I → W) (b : I → M), (∀ p p' q, N (p + p') q = N p q + N p' q) → (∀ (c : ℂ) p q, N (c • p) q = c * N p q) → (∀ p q, N q p = star (N p q)) → (∀ p, N p p = 0 → p = 0) → Submodule.span ℂ (Set.range a) = ⊤ → (∀ i j, N (b j) (b i) = ⟪a j, a i⟫_ℂ) → ∃ Jm : W →ₗ⋆[ℂ] M, (∀ i, Jm (a i) = b i) ∧ ∀ ξ η, N (Jm η) (Jm ξ) = ⟪η, ξ⟫_ℂ := by sorry

alias «GlobalTheory».«T».«exists_conjLinear_of_gram_eq'» := P2M_GlobalTheory_T_exists_conjLinear_of_gram_eq__5e1198596e43
