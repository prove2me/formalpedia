-- Prove2me | Theorems.hex_9d.hex_4a.Thm_RamanujanNested_chainS_satisfies_recursion
-- name    : RamanujanNested.chainS_satisfies_recursion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:00:50.109436+00:00
-- url     : https://prove2.me/theorems/9d4a117f-98e2-534f-a3ce-fd3ae87cef23
-- title:
--   Ramanujan Nested: chain S satisfies recursion
-- statement:
--   **The identity chain, any root order `n ≥ 2`, both parities uniformly.**
--   The closed form `R_k = N+k-1` satisfies `R_k = ((-1)^n + altSum n R_k · R_{k+1})^{1/n}`
--   for every `k`: the radicand simplifies EXACTLY to `R_k^n` via `altSum_identity`
--   (since `R_{k+1} = R_k + 1`), and then `(R_k^n)^{1/n} = R_k` since `R_k ≥ 0`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L91-L112
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L91-L112

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset

theorem RamanujanNested.chainS_satisfies_recursion {n : ℕ} (hn : 2 ≤ n) (N k : ℕ) (hN : 2 ≤ N) :
    chainClosedFormS N k =
      ((-1 : ℝ) ^ n + altSum n (chainClosedFormS N k) * chainClosedFormS N (k + 1)) ^
        (1 / (n : ℝ)) := by sorry
