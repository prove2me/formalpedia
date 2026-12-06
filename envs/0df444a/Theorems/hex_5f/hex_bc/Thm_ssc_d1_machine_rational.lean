-- Prove2me | Theorems.hex_5f.hex_bc.Thm_ssc_d1_machine_rational
-- name    : ssc_d1_machine_rational
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:53.474013+00:00
-- url     : https://prove2.me/theorems/5fbca506-1e0e-5c0a-a452-d1f3b09a80d8
-- title:
--   Single-tape exact rational arithmetic
-- statement:
--   For each of the four rational operations, one fixed deterministic machine returns the reduced result in polynomially many transitions and tape cells in the binary operand lengths.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_6b.hex_e1.Def_SscBinaryRat

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords

theorem ssc_d1_machine_rational (op : Fin 4) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ),0<d ∧ ∀a b : ℚ,
      let word := (framed (BinaryRat.write a) (BinaryRat.write b)).map Ssc.bit
      let value := (![a+b,a-b,a*b,a/b] : Fin 4→ℚ) op
      ∃ t≤(word.length+2)^d,HaltsUsing M word (fun out=>out=BinaryRat.write value) t ((word.length+2)^d) := by sorry
