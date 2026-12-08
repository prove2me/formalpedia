-- Prove2me | Theorems.hex_5d.hex_3d.Thm_HKOT23_FiniteDecoder_offset_binary_from_shifted_word
-- name    : HKOT23.FiniteDecoder.offset_binary_from_shifted_word
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:09:42.695545+00:00
-- url     : https://prove2.me/theorems/5d3d4f7b-0d08-5b0b-8239-b72d3669724e
-- title:
--   Fixed-point readout from a shifted signed word
-- statement:
--   Represent an integer shifted by the offset 2^m in a sign-magnitude word with m+1 magnitude bits. If the shifted integer is nonnegative, reverse the magnitude bits to obtain the big-endian offset-binary representation of the original integer. Reading this word at fractional point f gives the original integer divided by 2^f.
-- source:
--   Finite-arithmetic auxiliary for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership HermiteWordCircuit.Prefix

theorem HKOT23.FiniteDecoder.offset_binary_from_shifted_word (m f : ℕ) (u : Fin (m+2) → Bool) (a : ℤ)
    (hlo : -(2:ℤ)^m ≤ a) (hu : signedValue u = a + (2:ℤ)^m) :
    fpVal (m+1) f (fun i => u i.rev.succ) = (a:ℝ)/(2:ℝ)^f := by sorry
