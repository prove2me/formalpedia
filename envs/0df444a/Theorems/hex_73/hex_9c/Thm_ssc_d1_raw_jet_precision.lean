-- Prove2me | Theorems.hex_73.hex_9c.Thm_ssc_d1_raw_jet_precision
-- name    : ssc_d1_raw_jet_precision
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.35989+00:00
-- url     : https://prove2.me/theorems/739ce4c1-603c-5e7f-8379-6e072880c7a9
-- title:
--   Precision of recombination from the supplied Taylor coefficients
-- statement:
--   Approximating the supplied Taylor coefficients at the stated per-node precision preserves p bits after truncated division by each local weight and recombination. No independent accuracy assumption on the quotients is needed.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, finite precision of the raw Taylor coefficients. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_be.hex_ed.Def_SscLocalJets

theorem ssc_d1_raw_jet_precision {a : ℕ} (u M p : ℕ) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (exact approx : Ssc.D1.Grid a → Polynomial ℚ) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    (∀ t ∈ nodes, ∀ j < order t, padicNorm 2 ((approx t).coeff j - (exact t).coeff j) ≤
      1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.recoverLocalJets rep u h approx -
      Ssc.D1.recoverLocalJets rep u h exact) ≤ 1/(2:ℚ)^p := by sorry
