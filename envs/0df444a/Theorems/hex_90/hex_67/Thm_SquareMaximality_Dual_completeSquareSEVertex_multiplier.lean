-- Prove2me | Theorems.hex_90.hex_67.Thm_SquareMaximality_Dual_completeSquareSEVertex_multiplier
-- name    : SquareMaximality.Dual.completeSquareSEVertex_multiplier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:21:03.020222+00:00
-- url     : https://prove2.me/theorems/9067f0c2-546b-597c-b515-7745aa45bfd9
-- title:
--   Dual: complete Square SEVertex multiplier
-- statement:
--   A complete-square vertex receives the sharp local multiplier bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L408-L419
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L408-L419

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.completeSquareSEVertex_multiplier
    {κ : ℝ} (h : HalfPlaneResistanceBound κ)
    {V : Type} [Fintype V]
    (G : SimpleGraph V) (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hv : ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) ∈
      completeSquareSEVertices G coord) :
    Real.exp κ ≤ wordsPrefixMultiplier G coord k := by sorry
