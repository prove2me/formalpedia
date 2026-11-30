-- Prove2me | Theorems.hex_64.hex_e0.Thm_GlobalTheory_eigenProjections_of_comaximal
-- name    : GlobalTheory.eigenProjections_of_comaximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:35.263088+00:00
-- url     : https://prove2.me/theorems/64e0cb88-e62a-4834-9b27-b45d54d3017d
-- title:
--   Global Theory: eigen Projections of comaximal
-- statement:
--   The Global Theory construction uses the eigen Projections of comaximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenProjectionsOfComaximal.lean#L6-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenProjectionsOfComaximal.lean#L6-L70

import Mathlib
import Definitions.hex_40.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionsOfComaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.eigenProjections_of_comaximal :
    ∀ (R F : Type) [CommRing R] [CommRing F] (a : ℕ) (t : Fin a → (F →+* R)),
      (∀ i j, i ≠ j → Ideal.span (Set.range fun x => t i x - t j x) = ⊤) →
      ∃ e : Fin a → R ⊗[ℤ] F, ∀ (M : Type) [AddCommGroup M] (Θ : R ⊗[ℤ] F →+* AddMonoid.End M)
        (i l : Fin a) (m : M), (∀ c : F, Θ (1 ⊗ₜ c) m = Θ (t l c ⊗ₜ 1) m) →
          Θ (e i) m = if i = l then m else 0 := by sorry
