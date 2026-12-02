-- Prove2me | Theorems.hex_ac.hex_b3.Thm_SquareMaximality_Dual_squareLatticeEntropy_nonneg
-- name    : SquareMaximality.Dual.squareLatticeEntropy_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:12:41.149381+00:00
-- url     : https://prove2.me/theorems/acb32e31-8024-54fc-9975-ad05c673b154
-- title:
--   Dual: square Lattice Entropy nonneg
-- statement:
--   The square-lattice entropy is nonnegative, independently of the Tapp
--   reduction.  This follows from its proved kernel-integral representation and
--   pointwise nonnegativity of `arcosh`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L36-L39
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L36-L39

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

theorem SquareMaximality.Dual.squareLatticeEntropy_nonneg : 0 ≤ squareLatticeEntropy := by sorry
