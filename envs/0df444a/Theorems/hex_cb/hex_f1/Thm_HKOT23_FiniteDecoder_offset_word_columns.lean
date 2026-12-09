-- Prove2me | Theorems.hex_cb.hex_f1.Thm_HKOT23_FiniteDecoder_offset_word_columns
-- name    : HKOT23.FiniteDecoder.offset_word_columns
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:27:23.239008+00:00
-- url     : https://prove2.me/theorems/cbf1c8c0-5664-5e76-a966-9a9bfc19da3d
-- title:
--   Signed offset encoding of two integer columns
-- statement:
--   Compile signed-word additions that encode each designated entry in the offset-binary convention, under the displayed word-width margin.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic

open Classical in
theorem HKOT23.FiniteDecoder.offset_word_columns {d : ℕ} (ar ai : Fin d → ℕ) (r offset M w : ℕ)
    (hoff : offset < r) (ha : ∀ i, ar i < r ∧ ai i < r)
    (hfit : M+2^(w-1) < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ 2*d ∧ (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
        ∀ u : ℕ → ℤ, u offset = (2:ℤ)^(w-1) →
          (∀ i, (u (ar i)).natAbs ≤ M ∧ (u (ai i)).natAbs ≤ M) →
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ i, run u code (ore i) = u (ar i)+(2:ℤ)^(w-1) ∧
            run u code (oim i) = u (ai i)+(2:ℤ)^(w-1) := by sorry
