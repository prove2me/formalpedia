-- Prove2me | Theorems.hex_d8.hex_5c.Thm_GlobalTheory_EtaleDescent_exists_etale_polynomial_model_of_directed_union
-- name    : GlobalTheory.EtaleDescent.exists_etale_polynomial_model_of_directed_union
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:36.021294+00:00
-- url     : https://prove2.me/theorems/d85c0a65-147f-4ae1-a1d8-c93b00363d4c
-- title:
--   Etale Descent: exists etale polynomial model of directed union
-- statement:
--   The Etale Descent construction uses the exists etale polynomial model of directed union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtalePolynomialModelOfDirectedUnion.lean#L9-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtalePolynomialModelOfDirectedUnion.lean#L9-L69

import Mathlib
import Definitions.hex_6c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfDirectedUnion
import Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtalePolynomialModelOfDirectedUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.EtaleDescent
open TensorProduct

theorem GlobalTheory.EtaleDescent.exists_etale_polynomial_model_of_directed_union :
    ∀ (T : Type) [CommRing T] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (𝒜 : ι → Subring T), Monotone 𝒜 → (∀ x : T, ∃ i, x ∈ 𝒜 i) →
    ∀ (E : Type) [CommRing E] [Algebra (Polynomial T) E] [Algebra.Etale (Polynomial T) E],
    ∃ (i : ι) (E₀ : Type) (_ : CommRing E₀) (_ : Algebra (Polynomial (𝒜 i)) E₀),
      Algebra.Etale (Polynomial (𝒜 i)) E₀ ∧
      letI : Algebra (Polynomial (𝒜 i)) (Polynomial T) := (Polynomial.mapRingHom (𝒜 i).subtype).toAlgebra
      Nonempty (TensorProduct (Polynomial (𝒜 i)) (Polynomial T) E₀ ≃ₐ[Polynomial T] E) := by sorry
