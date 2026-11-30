-- Prove2me | Theorems.hex_da.hex_fb.Thm_GlobalTheory_T_exists_eigen_projections_tensor_of_comaximal
-- name    : GlobalTheory.T.exists_eigen_projections_tensor_of_comaximal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:18.969467+00:00
-- url     : https://prove2.me/theorems/dafbeb05-ba99-4b5f-ac47-740e18a8b543
-- title:
--   T: exists eigen projections tensor of comaximal
-- statement:
--   The T construction uses the exists eigen projections tensor of comaximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenProjectionsOfComaximalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenProjectionsOfComaximalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_40.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionsOfComaximal
import Mathlib
import Definitions.hex_02.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionsOfComaximalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_eigen_projections_tensor_of_comaximal : ∀ (R F : Type) [CommRing R] [CommRing F] (a : ℕ) (t : Fin a → (F →+* R)), (∀ i j, i ≠ j → Ideal.span (Set.range fun x => t i x - t j x) = ⊤) → ∃ e : Fin a → R ⊗[ℤ] F, ∀ (M : Type) [AddCommGroup M] (Θ : R ⊗[ℤ] F →+* AddMonoid.End M) (i l : Fin a) (m : M), (∀ c : F, Θ (1 ⊗ₜ c) m = Θ (t l c ⊗ₜ 1) m) → Θ (e i) m = if i = l then m else 0 := by sorry
