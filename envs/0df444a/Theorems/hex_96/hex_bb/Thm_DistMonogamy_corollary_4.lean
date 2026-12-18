-- Prove2me | Theorems.hex_96.hex_bb.Thm_DistMonogamy_corollary_4
-- name    : DistMonogamy.corollary_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:18.325674+00:00
-- url     : https://prove2.me/theorems/96bb677a-9611-56eb-870f-6ebd6ae3a8b1
-- title:
--   Corollary 4 (invariance under tensor power): $\rho_{AB}$ $(p,q)$-extendible $\Rightarrow$ $\rho_{AB}^{\otimes n}$ $(p,q)$-extendible
-- statement:
--   Let $1\le q\le p$. If a state $\rho_{AB}$ is $(p,q)$-extendible, then so is $\rho_{AB}^{\otimes n}$ (on $A^{\otimes n}\otimes B^{\otimes n}$, with respect to $B^{\otimes n}$) for every $n\in\mathbb N$.
--
--   Differences from the source:
--   - reading: Definition 2: (p,q)-extendible 'with p ≥ q', processed q-subsets S ⊆_q [p+q] → 1 ≤ q and q ≤ p; reason: Definition 2 is stated for p ≥ q, and its q-subsets are the processed groups of extension systems, so q ≥ 1 (the paper's k-extendibility is the case (k−1, 1))
--   - encoding: (p,q)-extension with arbitrary finite-dimensional B_i (Definition 2) → PQExtendible with B_i = ℂ^{m i}, m arbitrary; reason: every finite-dimensional system is ℂ^m for some m
--   - encoding: ∀ n ∈ ℕ; ρ^{⊗n}_AB on (AB)^{⊗n} → ∀ n : ℕ (n = 0 included); tensorPowState ρ n on (Fin n → A) × (Fin n → B); reason: n = 0 is the trivial one-dimensional state, which is extendible; the reordering of (AB)^{⊗n} as A^{⊗n} ⊗ B^{⊗n} is canonical
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Corollary 4, p. 3

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

namespace DistMonogamy

/-- Corollary 4 (Invariance under tensor power), arXiv:2607.08591v2, p. 3. If a state `ρ_{AB}`
is `(p,q)`-extendible, then so is `ρ_{AB}^{⊗n}` (as a state on `A^{⊗n} ⊗ B^{⊗n}`, extendible
on `B^{⊗n}`) for every `n ∈ ℕ`. -/
theorem corollary_4 (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : PQExtendible p q ρ) (n : ℕ) :
    PQExtendible p q (tensorPowState ρ n) := by sorry

end DistMonogamy
