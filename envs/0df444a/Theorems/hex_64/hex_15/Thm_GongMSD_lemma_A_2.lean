-- Prove2me | Theorems.hex_64.hex_15.Thm_GongMSD_lemma_A_2
-- name    : GongMSD.lemma_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:29.151574+00:00
-- url     : https://prove2.me/theorems/64154351-786d-5908-9636-f75c5f9cd6ed
-- title:
--   Lemma A.2 — $T(\ell_1,\ell_2,s)=0$ with $S$ of full support forces $n\ge2\dim L$
-- statement:
--   Let $L,S\subseteq F^n$ be subspaces, $S\ne0$, such that $S$ has support at every coordinate (for every $i$ some $s\in S$ has $s_i\ne0$), and $T(\ell_1,\ell_2,s)=\sum_i\ell_{1i}\ell_{2i}s_i=0$ for all $\ell_1,\ell_2\in L$, $s\in S$. Then $n\ge2\dim L$.
--
--   Differences from the source:
--   - generalization: $\mathbb F_q$-linear spaces → spaces over any field $F$; reason: the induction and Lemma A.3 hold over every field; specializes to $\mathbb F_q$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Lemma A.2, p. 62

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Lemma A.2** (arXiv:2608.09727v1, p. 62; stated over any field). If `S ≠ 0` has support at every
coordinate and `T(l₁, l₂, s) = Σ_i l₁ᵢ l₂ᵢ sᵢ = 0` for all `l₁, l₂ ∈ L`, `s ∈ S`, then
`n ≥ 2 dim L`. -/
theorem lemma_A_2 {F : Type*} [Field F] {n : ℕ} (L S : Submodule F (Fin n → F)) (hS : S ≠ ⊥)
    (hsupp : ∀ i, ∃ s ∈ S, s i ≠ 0)
    (hT : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ s ∈ S, ∑ i, l₁ i * l₂ i * s i = 0) :
    2 * Module.finrank F L ≤ n := by sorry

end GongMSD
