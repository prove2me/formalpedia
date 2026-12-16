-- Prove2me | Theorems.hex_c2.hex_ab.Thm_Sublemma_MO_mo_468393
-- name    : Sublemma.MO.mo_468393
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:57.800257+00:00
-- url     : https://prove2.me/theorems/c2aba723-b5bf-5765-bbb1-4cd3c0f17c81
-- title:
--   A boundary case for prefix symmetrization
-- statement:
--   Let $B(n,r)$ mean that substituting prefix sums for the variables and summing over all permutations gives a bijection on symmetric homogeneous rational polynomials of degree $r$ in $n$ variables. Is $(1\le n\Rightarrow B(n,r))\iff(r\text{ even}\lor n=1\lor r=1)$ true for all natural $n,r$?
-- source:
--   https://mathoverflow.net/questions/468393

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.MvPolynomial.Monad
import Definitions.hex_7a.hex_20.Def_Sublemma_Defs_mo_468393

set_option autoImplicit false

open Sublemma.Defs.mo_468393
open MvPolynomial
open Problem

namespace Sublemma.MO
theorem mo_468393 : ∀ n r : ℕ, 1 ≤ n →
      Set.BijOn prefixSymmetrization (symmetricHomogeneous n r) (symmetricHomogeneous n r) ↔
        Even r ∨ n = 1 ∨ r = 1 := by sorry
end Sublemma.MO
