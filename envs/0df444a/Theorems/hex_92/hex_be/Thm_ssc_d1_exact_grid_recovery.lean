-- Prove2me | Theorems.hex_92.hex_be.Thm_ssc_d1_exact_grid_recovery
-- name    : ssc_d1_exact_grid_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.526131+00:00
-- url     : https://prove2.me/theorems/92bebee6-7af1-5249-bb83-7019494ef3d7
-- title:
--   Exact scaled Hermite reconstruction of the deformation at the origin
-- statement:
--   For a rational polynomial of degree at most M(2L−1), recombining its true Taylor expansions in the scaled local coordinates gives its exact value at zero for every consistent set of dyadic grid representatives.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, exact tapered Hermite reconstruction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_be.hex_ed.Def_SscLocalJets

theorem ssc_d1_exact_grid_recovery {a : ℕ} (u M : ℕ) (hu : 0 < u) (uM : u ≤ M)
    (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ q, (rep q : Ssc.D1.Grid a)=q)
    (F : Polynomial ℚ) (degree : F.natDegree ≤ M*(2*2^a-1)) :
    let h := (3*M+u-1)/u
    Ssc.D1.recoverLocalJets rep u h (fun t => F.comp
      (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)) = F.eval 0 := by sorry
