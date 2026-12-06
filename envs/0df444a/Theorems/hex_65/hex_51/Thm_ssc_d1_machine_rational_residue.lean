-- Prove2me | Theorems.hex_65.hex_51.Thm_ssc_d1_machine_rational_residue
-- name    : ssc_d1_machine_rational_residue
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:05.672539+00:00
-- url     : https://prove2.me/theorems/65512dee-bbda-5daf-a036-20894a7d2e84
-- title:
--   Compute exact rational residues on the TM
-- statement:
--   For any precision and normalized rational, a fixed single-tape TM computes the product of the modular numerator and the ZMod inverse of the denominator in polynomial time and space.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_20.hex_cd.Def_SscRationalResidueMachine

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords

theorem ssc_d1_machine_rational_residue :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ (p : ℕ) (x : ℚ),
      let word := (framed (natWord p) (BinaryRat.write x)).map Ssc.bit
      ∃ t≤(word.length+2)^D,HaltsUsing M word (fun out=>out=ResidueFunction.write p (rationalResidue p x)) t ((word.length+2)^D) := by sorry
