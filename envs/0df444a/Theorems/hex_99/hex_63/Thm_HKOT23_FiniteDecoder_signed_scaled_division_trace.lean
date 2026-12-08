-- Prove2me | Theorems.hex_99.hex_63.Thm_HKOT23_FiniteDecoder_signed_scaled_division_trace
-- name    : HKOT23.FiniteDecoder.signed_scaled_division_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:26:17.383801+00:00
-- url     : https://prove2.me/theorems/99639d6a-fc2e-5388-bda0-482a6fa97944
-- title:
--   Safe signed arithmetic trace for scaled truncation
-- statement:
--   A six-instruction trace computes signed truncation of an integer times a scale divided by a positive denominator. The trace preserves all registers below its fresh block and satisfies the stated word-width constraints. With a binary scale, this implements the fixed-point projector rounding operation.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.signed_scaled_division_trace (r a scale denominator w : ℕ) (ha : a < r) (hs : scale < r) (hd : denominator < r) :
    ∃ code : List Instruction, code.length = 6 ∧
      ∀ u : ℕ → ℤ, 0 < u denominator → 2*(u denominator).natAbs ≤ 2^w →
        (u scale).natAbs*(u a).natAbs+1 < 2^w →
        safe w u code ∧ (∀ j < r, run u code j = u j) ∧
        run u code (r+5) =
          if u a < 0 then -((u scale)*(-u a) / (u denominator))
          else (u scale)*(u a) / (u denominator) := by sorry
