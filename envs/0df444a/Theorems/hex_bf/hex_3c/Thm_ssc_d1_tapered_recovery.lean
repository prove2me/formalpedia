-- Prove2me | Theorems.hex_bf.hex_3c.Thm_ssc_d1_tapered_recovery
-- name    : ssc_d1_tapered_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.420902+00:00
-- url     : https://prove2.me/theorems/bf3c183e-e5e1-55c3-b3a8-33542922088c
-- title:
--   Tapered Hermite recovery of a rational coordinate to p bits
-- statement:
--   Given only the first prescribed Taylor coefficients of a bounded-degree rational polynomial at each active grid point, at precision p+8hD_t+8M(a+1), the explicit recombination has two-adic error at most 2^(-p) at the origin.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, scalar finite-precision recovery. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_be.hex_ed.Def_SscLocalJets

theorem ssc_d1_tapered_recovery {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (F : Polynomial ℚ)
    (degree : F.natDegree ≤ M*(2*2^a-1)) (data : Ssc.D1.Grid a → Polynomial ℚ) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let exact := fun t : Ssc.D1.Grid a => F.comp
      (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)
    (∀ t ∈ nodes, ∀ j < order t, padicNorm 2 ((data t).coeff j - (exact t).coeff j) ≤
      1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.recoverLocalJets rep u h data - F.eval 0) ≤ 1/(2:ℚ)^p := by sorry
