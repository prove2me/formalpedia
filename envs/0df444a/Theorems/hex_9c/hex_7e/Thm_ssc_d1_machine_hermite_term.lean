-- Prove2me | Theorems.hex_9c.hex_7e.Thm_ssc_d1_machine_hermite_term
-- name    : ssc_d1_machine_hermite_term
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:10.806822+00:00
-- url     : https://prove2.me/theorems/9c7ed95c-ab24-501e-85cf-0d0c3aaf658c
-- title:
--   Evaluate a complete Hermite summand on the TM
-- statement:
--   For any shift and order, a single-tape machine computes the exact rational term from the local sample row in polynomial time and space.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_ff.hex_3e.Def_SscHermiteTerm

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem ssc_d1_machine_hermite_term :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ (a u m p i : ℕ) (c t : Grid a)
      (data : ∀j : Grid a,ℕ→ZMod (2^nodePrecision u m p j)),
      let h := (3*m+u-1)/u
      let row := HermiteQuotient.dataWord (HermiteIndices.degree u h t.val) (data t)
      let word := (packed (![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord t.val,natWord i,row] : Store 7)).map Ssc.bit
      ∃ steps≤(word.length+2)^D,HaltsUsing M word (fun out=>out=BinaryRat.write (RationalJet.gridTerm c u m p data t i))
        steps ((word.length+2)^D) := by sorry
