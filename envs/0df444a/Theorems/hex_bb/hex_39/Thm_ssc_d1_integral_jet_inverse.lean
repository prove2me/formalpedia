-- Prove2me | Theorems.hex_bb.hex_39.Thm_ssc_d1_integral_jet_inverse
-- name    : ssc_d1_integral_jet_inverse
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:00.456702+00:00
-- url     : https://prove2.me/theorems/bb39a994-0a3e-5a8c-9851-7828e6229211
-- title:
--   Integral inverse jet at each actual grid node
-- statement:
--   The shifted Hermite weight and its explicit inverse modulo z^k have coefficients of two-adic norm at most one. The inverse is the finite geometric sum in one minus the local weight.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, integrality of the reciprocal in scaled coordinates. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_be.hex_ed.Def_SscLocalJets

theorem ssc_d1_integral_jet_inverse {a : ℕ} (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ q, (rep q : Ssc.D1.Grid a)=q)
    (u h k : ℕ) (t : Ssc.D1.Grid a) :
    let E := Ssc.D1.localGridWeight rep u h t
    let Q := Ssc.D1.inverseJet k E
    (∀ j, padicNorm 2 (E.coeff j) ≤ 1 ∧ padicNorm 2 (Q.coeff j) ≤ 1) ∧
      (Polynomial.X:Polynomial ℚ)^k ∣ E*Q-1 := by sorry
