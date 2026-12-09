-- Prove2me | Theorems.hex_d6.hex_d2.Thm_HKOT23_FiniteDecoder_power_and_max_score_arithmetic_trace
-- name    : HKOT23.FiniteDecoder.power_and_max_score_arithmetic_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:15:38.883482+00:00
-- url     : https://prove2.me/theorems/d6d2b882-86be-535f-8378-b171ab93f218
-- title:
--   Safe arithmetic program for an exact maximum-score column of a matrix power
-- statement:
--   An explicit signed word program computes a Gaussian-integer matrix power and then reads the real and imaginary entries of a maximum squared-norm column. All stages preserve the original registers.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic
open Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.power_and_max_score_arithmetic_trace {d : ℕ} (hd : 0 < d) (ar ai ir ii : Fin d → Fin d → ℕ)
    (r zero B w v : ℕ) (hz : zero < r)
    (ha : ∀ i j, ar i j < r ∧ ai i j < r) (hi : ∀ i j, ir i j < r ∧ ii i j < r)
    (hB : 0 < B) :
    let M := (2*d*B)^v
    M < 2^w → 2*((2*d)*(M*M)) < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ 9*d^3*v + d*(4*d) + (2*d+3)*d ∧
      (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 →
        (∀ i j, u (ir i j) = (Section5IntegerMatrix.one d).re i j ∧
          u (ii i j) = (Section5IntegerMatrix.one d).im i j) →
        (∀ i j, (u (ar i j)).natAbs ≤ B ∧ (u (ai i j)).natAbs ≤ B) →
        let T : Section5IntegerMatrix d := ⟨fun i j => u (ar i j),fun i j => u (ai i j)⟩
        let Y := T.power v
        safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        ∃ j : Fin d, (∀ k, Y.columnScore k ≤ Y.columnScore j) ∧
          ∀ i, run u code (ore i) = Y.re i j ∧ run u code (oim i) = Y.im i j := by
  sorry
