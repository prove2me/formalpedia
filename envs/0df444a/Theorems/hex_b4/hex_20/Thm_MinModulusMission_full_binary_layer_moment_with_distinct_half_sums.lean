-- Prove2me | Theorems.hex_b4.hex_20.Thm_MinModulusMission_full_binary_layer_moment_with_distinct_half_sums
-- name    : MinModulusMission.full_binary_layer_moment_with_distinct_half_sums
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-21T13:16:26.261357+00:00
-- url     : https://prove2.me/theorems/b420ec6f-baf2-4bc8-b977-3e33809f88c4
-- title:
--   Full binary-layer moment using distinct halved sums
-- statement:
--   Let $g$ be any $n$-tuple in an abelian group. Write $C_r$ for the set of sums of exactly $r$ tuple entries, with repetition, and put $L_{m,j}=C_m+2\cdot C_j$. Fix arbitrary nonnegative integers $m,j,t$.
--
--   Use sources $(y,S)$ with $y\in C_j$ a distinct group value and $S$ a set of $m+2$ coordinates; their value is $2y+\sum_{i\in S}g_i$. Let $Z$ count sources whose value lies in $L_{m,j+1}$. Put $V=L_{m+2,j}\setminus L_{m,j+1}$, and for $x\in V$ let $r_x$ count sources of value $x$. Put $P=\sum_{x\in V}\binom{r_x}{2}$. Then
--   $$t\,|C_j|\binom n{m+2}\le\binom{t+1}{2}|V|+P+tZ.$$
--
--   Every value in $V$ has a source of this form: a repeated coordinate in the residual multiset would move into the halved sum and put the value in the next layer. Thus all halved degrees $j$ are covered, counting each halved value only once. No validity, parity, injectivity, or finiteness assumption on the ambient group is required. This is a counting interface; no upper bound on $P+tZ$ or min-modulus conclusion is asserted.

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
open scoped Classical Pointwise

theorem MinModulusMission.full_binary_layer_moment_with_distinct_half_sums
    {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : Fin n → G) (m j t : ℕ) :
    t * ((BinaryLayerExport.cover g Finset.univ j).card * n.choose (m+2)) ≤
      (t+1).choose 2 * (BinaryLayerExport.top g m j).card +
        BinaryLayerExport.collisions g m j + t * (BinaryLayerExport.landed g m j).card := by sorry
