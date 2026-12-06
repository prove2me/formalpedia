-- Prove2me | Theorems.hex_d2.hex_42.Thm_ssc_d1_extension_coordinates
-- name    : ssc_d1_extension_coordinates
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:29.575009+00:00
-- url     : https://prove2.me/theorems/d2428ea4-4c8a-56a2-8a68-127bec08417c
-- title:
--   A common extension with exactly eℓ scalar coordinates and enough interpolation points
-- statement:
--   One binary monic polynomial works for all positive precisions and truncation orders. Its truncated finite ring is in bijection with e times ell scalar residues. The 2^e binary-coordinate lifts have pairwise unit differences in this actual truncated ring.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, canonical finite-precision coordinate representation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_coordinates (e : ℕ) (he : 0 < e) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree=e ∧ (∀ j, f.coeff j=0 ∨ f.coeff j=1) ∧
      ∀ p ell : ℕ, 0 < ell →
        Nonempty (Ssc.D1.TruncatedExtension f p ell ≃ (Fin ell → Fin e → Ssc.D1.Scalars p)) ∧
        let g := f.map (Int.castRingHom (Ssc.D1.Scalars p))
        let V := (Polynomial.X : Polynomial (Ssc.D1.Extension f p))^ell
        let point := fun word : Fin e → Bool => AdjoinRoot.of V (AdjoinRoot.mk g (Ssc.D1.binaryPoint word))
        ∀ x y : Fin e → Bool, x≠y → IsUnit (point x-point y) := by sorry
