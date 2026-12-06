-- Prove2me | Theorems.hex_52.hex_d0.Thm_ssc_tm_residue_product
-- name    : ssc_tm_residue_product
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:28.594934+00:00
-- url     : https://prove2.me/theorems/52d0f410-7692-54dc-b6c3-c3f8448132f4
-- title:
--   Correctness of the fixed-width word multiplier
-- statement:
--   The polynomial-time stack program computes the exact product in the residue ring modulo two to the multiplicand width for every multiplier word.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_48.hex_16.Def_SscWordProductValue
import Mathlib.Data.ZMod.Basic

open Ssc Ssc.WordCode Ssc.WordArithmetic Ssc.WordProduct

theorem ssc_tm_residue_product {v : ℕ} (r : Ssc.WordProduct.Layout v) (s : Store v) :
    let x := s (multiplicand r)
    let y := s (multiplier r)
    let w := (WordProduct.program r).proc.result s (acc r)
    w.length=x.length ∧ (bitsValue w:ZMod (2^x.length))=(bitsValue x:ZMod (2^x.length))*(bitsValue y:ZMod (2^x.length)) := by sorry
