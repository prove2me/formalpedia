-- Prove2me | Theorems.hex_82.hex_a0.Thm_Sublemma_MO_mo_103107
-- name    : Sublemma.MO.mo_103107
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:30.485679+00:00
-- url     : https://prove2.me/theorems/82a0c472-17b1-5de4-995b-daea14e50c04
-- title:
--   A right integral under the adjoint action of a group algebra
-- statement:
--   Let $G$ be finite, $k$ a field and $T:G\to k$ satisfy $T(g)f(g)=f(1)T(g)$ for every $f:G\to k$ and $g\in G$. For its linear extension $\widetilde T$ to $k[G]$, show that $\widetilde T(\sum_g h_g\,g x g^{-1})=(\sum_g h_g)\widetilde T(x)$ for all $h,x\in k[G]$.
-- source:
--   https://mathoverflow.net/questions/103107

import Mathlib.Algebra.MonoidAlgebra.Support
import Definitions.hex_33.hex_26.Def_Sublemma_Defs_mo_103107

set_option autoImplicit false

open Sublemma.Defs.mo_103107
open Problem

namespace Sublemma.MO
theorem mo_103107 : ∀ (k G : Type) [Field k] [Group G] [Fintype G] (T : G → k), IsRightIntegral T →
    ∀ h x : MonoidAlgebra k G, Tlin T (ad h x) = eps h * Tlin T x := by sorry
end Sublemma.MO
