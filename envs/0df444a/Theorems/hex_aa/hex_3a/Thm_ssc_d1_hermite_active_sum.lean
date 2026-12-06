-- Prove2me | Theorems.hex_aa.hex_3a.Thm_ssc_d1_hermite_active_sum
-- name    : ssc_d1_hermite_active_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:17.294965+00:00
-- url     : https://prove2.me/theorems/aa3a5aa4-9569-539c-b175-9f4070fe95db
-- title:
--   The Hermite accumulator reads exactly the active finite grid terms
-- statement:
--   The computed residue is the modular reduction of the sum over the explicitly filtered grid of shifts and Taylor indices. This connects bounds for arbitrary partial sums to the actual output coordinate.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recombination at the origin. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms

theorem ssc_d1_hermite_active_sum {a : ℕ} (b : Ssc.D1.Grid a) (u M p : ℕ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    Ssc.D1.RationalJet.recover u M p (Ssc.D1.centeredGridRep b) data =
      Ssc.D1.rationalResidue p ((Ssc.D1.RationalJet.activeTerms (a:=a) u h).sum
        (fun x => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val)) := by sorry
