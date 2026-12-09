-- Prove2me | Theorems.hex_77.hex_ee.Thm_HKOT23_FiniteDecoder_max_score_column_arithmetic_trace
-- name    : HKOT23.FiniteDecoder.max_score_column_arithmetic_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:14:37.670875+00:00
-- url     : https://prove2.me/theorems/77ee3815-b64f-5d78-9e86-b2110972a25c
-- title:
--   Safe arithmetic program for a maximum-score integer column
-- statement:
--   Compile exact squared Gaussian-integer column norms and use the reversible-friendly signed selector to retain the entries of a maximizer, with a data-independent instruction schedule and a uniform bound.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.max_score_column_arithmetic_trace {d : ℕ} (hd : 0 < d) (ar ai : Fin d → Fin d → ℕ)
    (r zero M w : ℕ) (hz : zero < r) (ha : ∀ i j, ar i j < r ∧ ai i j < r)
    (hfit : 2*((2*d)*(M*M)) < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ d*(4*d) + (2*d+3)*d ∧
        (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, (u (ar i j)).natAbs ≤ M ∧ (u (ai i j)).natAbs ≤ M) →
          let A : Section5IntegerMatrix d := ⟨fun i j => u (ar i j),fun i j => u (ai i j)⟩
          safe w u code ∧ (∀ i<r, run u code i = u i) ∧
          ∃ j : Fin d, (∀ k, A.columnScore k ≤ A.columnScore j) ∧
            ∀ i, run u code (ore i) = A.re i j ∧ run u code (oim i) = A.im i j := by
  sorry
