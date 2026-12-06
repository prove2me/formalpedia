-- Prove2me | Theorems.hex_79.hex_c0.Thm_ssc_d1_extension_points
-- name    : ssc_d1_extension_points
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:29.757541+00:00
-- url     : https://prove2.me/theorems/79c08187-69f0-5f9c-99ce-dde63ea5b425
-- title:
--   Binary interpolation points have pairwise unit differences
-- statement:
--   For the polynomial quotient modulo 2^(p+1), the 2^e points represented by binary words of length e have pairwise unit differences when the defining polynomial reduces to an irreducible polynomial of degree e.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, pairwise unit differences. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_points {e : ℕ} (he : 0 < e) (p : ℕ) (f : Polynomial (Ssc.D1.Scalars p))
    (irr : Irreducible (f.map (Ssc.D1.reduction p))) (degree : (f.map (Ssc.D1.reduction p)).natDegree=e) :
    let point := fun word : Fin e → Bool => AdjoinRoot.mk f (Ssc.D1.binaryPoint word)
    ∀ x y : Fin e → Bool, x ≠ y → IsUnit (point x - point y) := by sorry
