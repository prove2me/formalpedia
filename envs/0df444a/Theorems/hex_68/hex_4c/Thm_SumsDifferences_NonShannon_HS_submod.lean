-- Prove2me | Theorems.hex_68.hex_4c.Thm_SumsDifferences_NonShannon_HS_submod
-- name    : SumsDifferences.NonShannon.HS_submod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:23.692223+00:00
-- url     : https://prove2.me/theorems/684cdaf7-fb04-4d25-97a9-0ff7ac0505e6
-- title:
--   Non Shannon: HS submod
-- statement:
--   **Submodularity** of `HS`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L79-L103
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L79-L103

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]

theorem SumsDifferences.NonShannon.HS_submod {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin n → ι → G) (S T : Finset (Fin n)) :
    HS s p v (S ∪ T) + HS s p v (S ∩ T) ≤ HS s p v S + HS s p v T := by sorry
