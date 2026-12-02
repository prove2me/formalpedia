-- Prove2me | Theorems.hex_bf.hex_60.Thm_SquareMaximality_Boundary_SpectralBound_latticeStep_injective_at
-- name    : SquareMaximality.Boundary.SpectralBound.latticeStep_injective_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:40.536398+00:00
-- url     : https://prove2.me/theorems/bf60c925-6241-524c-a82b-9b08f972a8fa
-- title:
--   Spectral Bound: lattice Step injective at
-- statement:
--   The Spectral Bound construction uses the lattice Step injective at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L91-L99
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L91-L99

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators

theorem SquareMaximality.Boundary.SpectralBound.latticeStep_injective_at {z w₁ w₂ : LatticePoint}
    (h₁ : faceLattice.Adj z w₁) (h₂ : faceLattice.Adj z w₂)
    (hstep : latticeStep z w₁ = latticeStep z w₂) : w₁ = w₂ := by sorry
