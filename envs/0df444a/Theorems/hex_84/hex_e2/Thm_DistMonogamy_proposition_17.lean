-- Prove2me | Theorems.hex_84.hex_e2.Thm_DistMonogamy_proposition_17
-- name    : DistMonogamy.proposition_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:25.384902+00:00
-- url     : https://prove2.me/theorems/84e2681d-3d93-548c-aac7-a547b1fcbba9
-- title:
--   Proposition 17: $\lambda\le\frac kn+\epsilon\big(1+\frac{2d}{(\lambda-\epsilon)(d-1)}\cdot\frac{n-k}{n}\big)$ for uniform extraction probability $\lambda>\epsilon$
-- statement:
--   Let $A=\mathbb C^d$ with $d\ge2$, $1\le k$, $2k\le n$, let $\sigma_{AB_1\dots B_n}$ be a state, and for every $k$-subset $S\subseteq[n]$ let $R_S:B_S\to D_S\cong C\oplus F$ be a channel. Suppose every $k$-subset extracts a state $\epsilon$-close to an EPR pair with $A$ (and a failure flag otherwise) with probability $\lambda$, where $0\le\epsilon<\lambda\le1$:
--   $$\tfrac12\big\|(\mathrm{id}_A\otimes R_S)(\sigma_{AB_S})-\rho^\lambda_{AD_S}\big\|_1\le\epsilon\quad\text{for every }k\text{-subset }S.$$
--   Then
--   $$\lambda\le\frac kn+\epsilon\Big(1+\frac{2d}{(\lambda-\epsilon)(d-1)}\cdot\frac{n-k}{n}\Big).$$
--
--   Differences from the source:
--   - reading: 'any k-subset S can extract a state ϵ-close to an EPR pair with A (and a failure flag otherwise), with probability λ_S = λ > ϵ' → ½‖(id_A ⊗ R_S)(σ_{AB_S}) − ρ^λ‖₁ ≤ ϵ for every k-subset S, with 0 ≤ ϵ < λ ≤ 1; reason: this is the hypothesis of Proposition 9 with λ_S = λ, whose setting the statement invokes (λ_S ∈ [0,1], ϵ ≥ 0)
--   - reading: an integer k ≤ n/2 and k-subsets S ⊆_k [n] → 1 ≤ k and 2 * k ≤ n; reason: k-subsets and C(n−1, k−1) (Eq. (3), Kneser graph) presuppose k ≥ 1; k ≤ n/2 is 2k ≤ n
--   - reading: d = dim A (no lower bound printed) → 2 ≤ d; reason: the statement is about extracting an EPR pair with A and the paper's bounds divide by d − 1; at d = 1, ρ^λ is a classical state that a channel can prepare outright, so the statement fails; d ≥ 2 is the implicit standing assumption
--   - encoding: arbitrary finite-dimensional systems B_i; B_S = ⊗_{i∈S} B_i; D_S ≅ C ⊕ F → B_i = ℂ^{m_i} with arbitrary m_i (index type Fin (m i)); B_S the pi type over {i // i ∈ S}; D_S the index type Fin d ⊕ Unit; reason: every finite-dimensional system is ℂ^m for some m; the pi type needs no ordering of S
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Proposition 17, p. 9

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

open MatrixMap

namespace DistMonogamy

/-- Proposition 17, arXiv:2607.08591v2, p. 9, Eq. (S2.1). In the setting of Proposition 9
(`A = ℂ^d`, `d ≥ 2`, `1 ≤ k ≤ n/2`, a state `σ_{A B_1 … B_n}`, channels
`R_S : B_S → D_S ≅ C ⊕ F` for the `k`-subsets `S`), suppose every `k`-subset extracts a state
`ϵ`-close to an EPR pair with `A` (and a failure flag otherwise) with probability
`λ_S = λ > ϵ`: `½ ‖(id_A ⊗ R_S)(σ_{A B_S}) − ρ^λ_{A D_S}‖₁ ≤ ϵ` for every `S`. Then
`λ ≤ k/n + ϵ (1 + 2d/((λ − ϵ)(d − 1)) · (n − k)/n)`. -/
theorem proposition_17 (n k d : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hd : 2 ≤ d)
    (m : Fin n → ℕ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : IsState σ) (lam ε : ℝ) (hε : 0 ≤ ε) (hεlam : ε < lam) (hlam : lam ≤ 1)
    (R : ∀ S : Finset (Fin n), MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hR : ∀ S : Finset (Fin n), S.card = k → IsChannel (R S))
    (hclose : ∀ S : Finset (Fin n), S.card = k →
      traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ R S) (marginal S σ)) (rhoLam d lam) ≤ ε) :
    lam ≤ (k : ℝ) / n +
      ε * (1 + 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) * (((n : ℝ) - k) / n)) := by sorry

end DistMonogamy
