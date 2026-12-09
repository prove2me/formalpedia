-- Prove2me | Theorems.hex_ae.hex_4f.Thm_HKOT23_FiniteDecoder_constant_word_prelude
-- name    : HKOT23.FiniteDecoder.constant_word_prelude
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:27:59.909283+00:00
-- url     : https://prove2.me/theorems/ae4fc5de-95e3-584a-bb15-adf5eecdbab8
-- title:
--   Safe initialization of signed word registers
-- statement:
--   A finite list of representable integer constants can be written with one instruction per word while preserving all input addresses.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic

open Classical in
theorem HKOT23.FiniteDecoder.constant_word_prelude (r w n : ℕ) (c : Fin n → ℤ) (h : ∀ i, (c i).natAbs < 2^w) :
    ∃ code : List Instruction, code.length = n ∧
      ∀ u : ℕ → ℤ, safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        ∀ i : Fin n, run u code (r+i) = c i := by sorry
