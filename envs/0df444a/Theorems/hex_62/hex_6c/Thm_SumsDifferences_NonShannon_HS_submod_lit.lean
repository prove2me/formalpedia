-- Prove2me | Theorems.hex_62.hex_6c.Thm_SumsDifferences_NonShannon_HS_submod_lit
-- name    : SumsDifferences.NonShannon.HS_submod_lit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:00:31.026565+00:00
-- url     : https://prove2.me/theorems/626c0d51-2bfc-4236-8c14-7b4115d25f4f
-- title:
--   Non Shannon: HS submod lit
-- statement:
--   The Non Shannon construction uses the HS submod lit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L123-L126
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L123-L126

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

theorem SumsDifferences.NonShannon.HS_submod_lit {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin n → ι → G) {S T U V : Finset (Fin n)}
    (hU : S ∪ T = U) (hV : S ∩ T = V) : HS s p v U + HS s p v V ≤ HS s p v S + HS s p v T := by sorry
