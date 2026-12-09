-- Prove2me | Theorems.hex_a6.hex_7c.Thm_HKOT23_FiniteSampler_fixed_column_compression
-- name    : HKOT23.FiniteSampler.fixed_column_compression
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:24.69039+00:00
-- url     : https://prove2.me/theorems/a67caffc-669f-50b9-b555-6df8587d3426
-- title:
--   Special unitary compression after eliminating a column
-- statement:
--   A special unitary fixing the first basis vector is block diagonal, with a special unitary block on the complementary coordinates.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open Matrix

open Classical in
theorem HKOT23.FiniteSampler.fixed_column_compression (n : ℕ) (U : Matrix.specialUnitaryGroup (Fin 1 ⊕ Fin n) ℂ)
    (hcol : ∀ i, U.val i (Sum.inl 0) = if i = Sum.inl 0 then 1 else 0) :
    ∃ V : Matrix.specialUnitaryGroup (Fin n) ℂ, U.val = Matrix.fromBlocks 1 0 0 V.val := by sorry
