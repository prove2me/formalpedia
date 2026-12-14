-- Prove2me | Theorems.hex_96.hex_4d.Thm_MittenQLDPC_lemma_1
-- name    : MittenQLDPC.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:31.203471+00:00
-- url     : https://prove2.me/theorems/964ddbb6-b247-524b-99a7-0eb4bb0ab05a
-- title:
--   Lemma 1 — symplectically dual representatives in the commutants are single-qubit logical operators
-- statement:
--   Let $H_X\in\mathbb F_2^{m_X\times n}$, $H_Z\in\mathbb F_2^{m_Z\times n}$ be the parity-check matrices of a CSS code ($H_XH_Z^T=0$) with $k=n-\operatorname{rank}H_X-\operatorname{rank}H_Z$ logical qubits. If $X_1,\dots,X_k\in\ker H_Z$ and $Z_1,\dots,Z_k\in\ker H_X$ satisfy $X_i\cdot Z_j=\delta_{ij}$, then $X_i$ and $Z_i$ are single-qubit $X$ and $Z$ logical operators for the $i$-th logical qubit: no $X_i$ lies in $\operatorname{rowspace}H_X$, no $Z_i$ in $\operatorname{rowspace}H_Z$, and the classes $[X_i]$ form a basis of $\ker H_Z/\operatorname{rowspace}H_X$ and the classes $[Z_i]$ a basis of $\ker H_X/\operatorname{rowspace}H_Z$ (dual to each other by $X_i\cdot Z_j=\delta_{ij}$).
--
--   Differences from the source:
--   - reading: "X_i and Z_i are single-qubit X and Z logical operators for the i-th logical qubit" → X_i ∉ rowspace H_X, Z_i ∉ rowspace H_Z, and the classes form bases of ker H_Z / rowspace H_X and ker H_X / rowspace H_Z; reason: the proof establishes non-membership; "for the i-th logical qubit" means the classes are dual bases of the logical spaces, which follows from the pairing and dim = k
--   - encoding: CSS code with k logical qubits; collections {X_i}, {Z_i}, i = 1..k → HX * HZᵀ = 0 with finite row types; families over a finite type ι with card ι = n − rank H_X − rank H_Z (in ℤ); reason: relabelling of 1..k; k as in (A25)
-- source:
--   arXiv:2607.28795v2, Lemma 1, p. 32

import Mathlib
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 1** (arXiv:2607.28795v2, pp. 32-33). Let `H_X`, `H_Z` be the parity-check matrices of a
CSS code (`H_X H_Zᵀ = 0`) with `k = n − rank H_X − rank H_Z` logical qubits, and let
`X_1, …, X_k ∈ ker H_Z`, `Z_1, …, Z_k ∈ ker H_X` satisfy `X_i · Z_j = δ_{ij}` (B1)-(B2) (the family
indexed by a type `ι` with `k` elements). Then the `X_i`, `Z_i` are single-qubit `X` and `Z` logical
operators of the `k` logical qubits: no `X_i` lies in `rowspace H_X`, no `Z_i` in `rowspace H_Z`,
and their classes form bases of `ker H_Z / rowspace H_X` and `ker H_X / rowspace H_Z`. -/
theorem lemma_1 {n mX mZ ι : Type*} [Fintype n] [Fintype mX] [Fintype mZ] [Fintype ι]
    [DecidableEq ι] (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (hCSS : HX * HZᵀ = 0)
    (X Z : ι → n → ZMod 2) (h : IsCanonicalLogicalBasis HX HZ X Z) :
    IsSingleQubitLogicalBasis HX HZ X Z := by sorry

end MittenQLDPC
