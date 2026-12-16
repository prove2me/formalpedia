-- Prove2me | Theorems.hex_b4.hex_d7.Thm_Sublemma_MO_mo_338173_v2
-- name    : Sublemma.MO.mo_338173_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:54.971893+00:00
-- url     : https://prove2.me/theorems/b4d70699-fb25-5f4f-898c-0e2e069ea5b7
-- title:
--   Newton sums for three integers
-- statement:
--   For integers $x,y,z$ let $e_1,e_2,e_3$ be their elementary symmetric functions. Start the sequence with $e_1$, $e_1^2-2e_2$, $e_1^3-3e_1e_2+3e_3$ and set $p_{k+3}=e_1p_{k+2}-e_2p_{k+1}+e_3p_k$ for $k\ge1$. Then $p_n=x^n+y^n+z^n$ for every $n\ge1$.
-- source:
--   https://mathoverflow.net/questions/338173

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_a7.hex_ad.Def_Sublemma_Defs_mo_338173

set_option autoImplicit false

open Sublemma.Defs.mo_338173

namespace Sublemma.MO
theorem mo_338173_v2 : ∀ x y z : ℤ, ∀ n : ℕ, 1 ≤ n →
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (n - 1) = x ^ n + y ^ n + z ^ n := by sorry
end Sublemma.MO
