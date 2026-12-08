-- Prove2me | Theorems.hex_ae.hex_6b.Thm_FermionicQC_code_distance
-- name    : FermionicQC.code_distance
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:51.853142+00:00
-- url     : https://prove2.me/theorems/ae6b5dd9-de6f-54e4-9da1-74907feafa42
-- title:
--   Sec. 9, code distance d_l = l (p. 17) — Code distance dₗ = l of the modified Shor family (43)
-- statement:
--   For every $l\ge2$ ($m=l^2$): the stabilizers (43) are those of a code (42), i.e. for some permutation $\tau$ of $\{0,\dots,2l^2-1\}$, $\{X_k\mid1\le k\le l^2-1\}=\{Z_k\}\cup\{Y_{k,j}\}$; and the code $L$ of (43) (joint $+1$ eigenspace of all $Z_k$, $Y_{k,j}$) has code distance $l$: some Pauli word of weight $l$ maps $L$ into itself without acting on $L$ as a scalar, and every such Pauli word has weight at least $l$.
--
--   Differences from the source:
--   - reading: code distance (not defined in the paper) → the least weight of a Pauli word that preserves L and is not a scalar on L; reason: the standard definition for stabilizer codes; for Pauli words, preserving L is equivalent to commuting with all stabilizers
--   - reading: 'a family of such codes' (form (42)) → ∃ τ with {X_k(τ)} = {Z_k} ∪ {Y_kj}; reason: the stabilizers (43) pair the Majorana operators as in (42)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 9, code distance d_l = l (p. 17)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_32.hex_4a.Def_FermionicQC_MajoranaCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 9, code distance d_l = l (p. 17).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 9, code distance `d_l = l`** (p. 17). For every `l ≥ 2`, the stabilizers (43) are those of a code (42):
for some permutation `τ` of `{0, …, 2l²-1}`, `{X_k | 1 ≤ k ≤ l²-1} = {Z_k} ∪ {Y_{k,j}}`; and the code of the family
(43) has code distance `l`. -/
theorem code_distance (l : ℕ) (hl : 2 ≤ l) :
    (∃ τ : Equiv.Perm (Fin (2 * (l * l))),
      {X | ∃ k : Fin (l * l), 1 ≤ k.val ∧ X = stabX (l * l) τ k} =
        {X | ∃ k, k + 2 ≤ l ∧ X = shorZ l k} ∪ {X | ∃ k j, k < l ∧ j + 2 ≤ l ∧ X = shorY l k j}) ∧
    HasCodeDistance (shorCodeSpace l) l := by sorry

end FermionicQC
