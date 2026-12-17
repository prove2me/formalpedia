-- Prove2me | Theorems.hex_60.hex_70.Thm_DistMonogamy_lemma_5
-- name    : DistMonogamy.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:25.796594+00:00
-- url     : https://prove2.me/theorems/6070c110-4f24-5d10-8d51-e158fc7253b3
-- title:
--   Lemma 5 (monotonicity under post-processing): $\rho_{AB}$ $(p,q)$-extendible $\Rightarrow$ $(\mathrm{id}_A\otimes\mathcal D)(\rho_{AB})$ $(p,q)$-extendible
-- statement:
--   Let $1\le q\le p$. If a state $\rho_{AB}$ is $(p,q)$-extendible, then so is $(\mathrm{id}_A\otimes\mathcal D)(\rho_{AB})$ for every channel $\mathcal D:B\to B'$ ($B'$ any finite-dimensional system).
--
--   Differences from the source:
--   - reading: Definition 2: (p,q)-extendible 'with p ≥ q', processed q-subsets S ⊆_q [p+q] → 1 ≤ q and q ≤ p; reason: Definition 2 is stated for p ≥ q, and its q-subsets are the processed groups of extension systems, so q ≥ 1 (the paper's k-extendibility is the case (k−1, 1))
--   - encoding: (p,q)-extension with arbitrary finite-dimensional B_i (Definition 2) → PQExtendible with B_i = ℂ^{m i}, m arbitrary; reason: every finite-dimensional system is ℂ^m for some m
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 5, p. 3

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

open MatrixMap

namespace DistMonogamy

/-- Lemma 5 (Monotonicity under post-processing), arXiv:2607.08591v2, p. 3. If a state `ρ_{AB}`
is `(p,q)`-extendible, then so is `(id_A ⊗ 𝒟)(ρ_{AB})` for every channel `𝒟 : B → B'`. -/
theorem lemma_5 (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype B'] (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : PQExtendible p q ρ) (𝒟 : MatrixMap B B' ℂ) (h𝒟 : IsChannel 𝒟) :
    PQExtendible p q ((MatrixMap.id A ℂ ⊗ₖₘ 𝒟) ρ) := by sorry

end DistMonogamy
