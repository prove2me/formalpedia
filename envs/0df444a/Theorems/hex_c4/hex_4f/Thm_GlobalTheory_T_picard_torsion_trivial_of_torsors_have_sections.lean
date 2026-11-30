-- Prove2me | Theorems.hex_c4.hex_4f.Thm_GlobalTheory_T_picard_torsion_trivial_of_torsors_have_sections
-- name    : GlobalTheory.T.picard_torsion_trivial_of_torsors_have_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:29.619707+00:00
-- url     : https://prove2.me/theorems/c44f5914-0c2f-4d77-a798-1a04c956e586
-- title:
--   T: picard torsion trivial of torsors have sections
-- statement:
--   The T construction uses the picard torsion trivial of torsors have sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardTorsionTrivialOfTorsorsHaveSectionsStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardTorsionTrivialOfTorsorsHaveSectionsStatement.lean#L6-L14

import Mathlib
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardTorsionTrivialOfTorsorsHaveSections
import Mathlib
import Definitions.hex_ca.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardTorsionTrivialOfTorsorsHaveSectionsStatement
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

theorem GlobalTheory.T.picard_torsion_trivial_of_torsors_have_sections : ∀ (B : Type) [CommRing B] (q : ℕ), 0 < q → IsUnit (q : B) →
    (∃ ζ : B, ζ ^ q = 1 ∧ ∀ k : ℕ, 0 < k → k < q → IsUnit (1 - ζ ^ k)) →
    (∀ (D : Type) [CommRing D] [Algebra B D], Module.Finite B D → Module.Projective B D →
      Module.FaithfullyFlat B D → ∀ act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D),
      Function.Bijective (Algebra.TensorProduct.productMap
        (Pi.algHom B (fun _ : Multiplicative (ZMod q) => D) (fun _ => AlgHom.id B D))
        (Pi.algHom B (fun _ : Multiplicative (ZMod q) => D) (fun g => (act g).toAlgHom))) → Nonempty (D →ₐ[B] B)) →
    ∀ c : CommRing.Pic B, c ^ q = 1 → c = 1 := by sorry
