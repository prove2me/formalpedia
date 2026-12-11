-- Prove2me | Theorems.hex_5b.hex_a2.Thm_GongMSD_proposition_3_2
-- name    : GongMSD.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:29.911594+00:00
-- url     : https://prove2.me/theorems/5ba2e79a-c2c1-5c96-8f21-a3d52915e778
-- title:
--   Proposition 3.2 — $k$ logical qudits and the Z-distance formula of an X-generator matrix
-- statement:
--   Let $s\ge1$, $q=2^s$, and $G\in\mathbb F_q^{m\times n}$ an X-generator matrix with $k$ logical rows. The CSS code spanned by the code states $|\bar u\rangle=\sum_{g\in\mathcal G_0}|\sum_{a\le k}u_ag_a+g\rangle$ on $n$ physical qudits has dimension $q^k$ ($k$ logical qudits), and its Z-distance — the least weight of a qudit Pauli $Z(v)$, $Z(v)|x\rangle=(-1)^{\mathrm{tr}(v\cdot x)}|x\rangle$, that preserves the code space and does not act on it as a scalar — equals the minimum Hamming weight of a vector orthogonal to the last $m-k$ rows of $G$ and not orthogonal to some of the first $k$ rows.
--
--   Differences from the source:
--   - encoding: the CSS code $\mathrm{CSS}(X,\mathcal G_0;Z,\mathcal G^\perp)$ [Wil26] → the span of the (unnormalized) code states of Eq. (167); reason: same space
--   - encoding: Z-distance of the quantum code → least weight of a $Z(v)$ preserving the code space and acting non-trivially (not as a scalar) on it; minimum over the empty set is $\infty$; reason: standard definition; normalization irrelevant
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Proposition 3.2, p. 14

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Proposition 3.2** (arXiv:2608.09727v1, p. 14). For an X-generator matrix `G ∈ F_q^{m×n}`
(`q = 2^s`) with `k` logical rows, the Galois-qudit CSS code (spanned by the code states
`|ū⟩ = Σ_{g ∈ 𝒢₀} |Σ_{a<k} u_a g_a + g⟩` on `n` physical qudits) has `k` logical qudits
(dimension `q^k`), and its Z-distance (least weight of a qudit `Z(v)` preserving the code but not
acting on it as a scalar) equals `min{wt v : v ⊥ rows k+1..m, v ̸⊥ some row 1..k}`. -/
theorem proposition_3_2 (s : ℕ) (hs : 1 ≤ s) {m n : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) :
    Module.finrank ℂ (codeSpace G k) = (2 ^ s) ^ k ∧ quantumZDistance G k = zDistance G k := by sorry

end GongMSD
