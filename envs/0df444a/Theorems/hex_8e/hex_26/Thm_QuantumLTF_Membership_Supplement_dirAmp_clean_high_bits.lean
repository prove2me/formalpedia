-- Prove2me | Theorems.hex_8e.hex_26.Thm_QuantumLTF_Membership_Supplement_dirAmp_clean_high_bits
-- name    : QuantumLTF.Membership.Supplement.dirAmp_clean_high_bits
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T23:55:11.225898+00:00
-- url     : https://prove2.me/theorems/8e26bd17-f94f-57ce-9a22-402e4daa3e03
-- title:
--   A direction register has zero high bits beyond its smallest logical width
-- statement:
--   If the direction fits in b qubits, then in a wider most-significant-bit-first register its amplitude equals the b-qubit amplitude tensored with a zero prefix. The identity concerns the actual bit encoding and holds for arbitrary register contents.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6, register dimension and support of the direction input.

import Mathlib
import Definitions.hex_d4.hex_79.Def_QuantumLTF_Membership_Supplement_dirAmp

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.dirAmp_clean_high_bits
    {n : ℕ} (a b : ℕ) (hn : n ≤ 2^b)
    (w : EuclideanSpace ℝ (Fin n)) (high : Qubits a) (low : Qubits b) :
    dirAmp (a+b) w (Fin.append high low) =
      if high = (fun _ : Fin a => false) then dirAmp b w low else 0 := by sorry
