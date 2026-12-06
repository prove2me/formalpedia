-- Prove2me | Theorems.hex_c6.hex_ca.Thm_ssc_d1_hermite_partial_sums
-- name    : ssc_d1_hermite_partial_sums
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:19.059023+00:00
-- url     : https://prove2.me/theorems/c6cace6c-718b-5f69-ab94-90cc7c090fdb
-- title:
--   One common denominator and magnitude bound for every partial Hermite sum
-- statement:
--   Every partial sum of grid terms has a reduced denominator dividing a single prescribed power of the grid factorial. The sum of magnitudes is bounded by the number of terms times a uniform bound, independently of their order.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, bit size of the interpolation accumulator. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms

theorem ssc_d1_hermite_partial_sums {a : ℕ} (b : Ssc.D1.Grid a) (u M p : ℕ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    let K := h*u
    let N := 2^(a+1)
    let L := N*K
    let V := p+8*h*2^a+8*M*(a+1)
    let J := L+L*K+K
    let B := ((N:ℚ)^L)*((K:ℚ)*(2:ℚ)^V*(2+((N:ℚ)+1)^L)^K)
    ∀ A : Finset (Ssc.D1.Grid a × Fin K),
      let value := A.sum (fun x => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val)
      value.den∣N.factorial^J ∧ |value|≤(A.card:ℚ)*B := by sorry
