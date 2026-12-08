-- Prove2me | Theorems.hex_c6.hex_39.Thm_HKOT23_FiniteDecoder_gaussian_matrix_product_trace
-- name    : HKOT23.FiniteDecoder.gaussian_matrix_product_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:26:00.737088+00:00
-- url     : https://prove2.me/theorems/c63973fa-8529-508b-a232-92fa7b9c32ae
-- title:
--   Safe arithmetic trace for a sequence of Gaussian integer matrices
-- statement:
--   Under explicit word-width bounds, the product of a sequence of Gaussian integer matrices started from an input accumulator is computed by a uniform bounded-word arithmetic trace. All original input registers are retained. The instruction count is nine times the cube of the dimension times the number of factors. Repeating the same factor gives exact matrix powers.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.gaussian_matrix_product_trace {d : ℕ} (ar ai : Fin d → Fin d → ℕ)
    (factors : List ((Fin d → Fin d → ℕ) × (Fin d → Fin d → ℕ)))
    (r zero N w : ℕ) (hz : zero < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hF : ∀ B ∈ factors, ∀ i j, B.1 i j < r ∧ B.2 i j < r)
    (hN : 1 ≤ (2*d)*N) (M : ℕ) (hfit : M*((2*d)*N)^factors.length < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length = (9*d^3)*factors.length ∧
      (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 →
        (∀ i j, (u (ar i j)).natAbs ≤ M ∧ (u (ai i j)).natAbs ≤ M) →
        (∀ B ∈ factors, ∀ i j, (u (B.1 i j)).natAbs ≤ N ∧ (u (B.2 i j)).natAbs ≤ N) →
        let A : Section5IntegerMatrix d := ⟨fun i j => u (ar i j),fun i j => u (ai i j)⟩
        let O : Section5IntegerMatrix d := ⟨fun i j => run u code (ore i j),fun i j => run u code (oim i j)⟩
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        O = factors.foldl (fun X Y => X.mul ⟨fun i j => u (Y.1 i j),fun i j => u (Y.2 i j)⟩) A := by sorry
