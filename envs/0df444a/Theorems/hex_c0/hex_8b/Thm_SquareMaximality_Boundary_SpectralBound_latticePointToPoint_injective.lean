-- Prove2me | Theorems.hex_c0.hex_8b.Thm_SquareMaximality_Boundary_SpectralBound_latticePointToPoint_injective
-- name    : SquareMaximality.Boundary.SpectralBound.latticePointToPoint_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:32.799366+00:00
-- url     : https://prove2.me/theorems/c08b6132-6fcb-5c43-977c-f68e74b07a9a
-- title:
--   Spectral Bound: lattice Point To Point injective
-- statement:
--   The Spectral Bound construction uses the lattice Point To Point injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L83-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L83-L89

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

theorem SquareMaximality.Boundary.SpectralBound.latticePointToPoint_injective :
    Function.Injective latticePointToPoint := by sorry
