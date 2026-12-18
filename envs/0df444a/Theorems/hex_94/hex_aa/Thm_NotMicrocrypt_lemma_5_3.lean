-- Prove2me | Theorems.hex_94.hex_aa.Thm_NotMicrocrypt_lemma_5_3
-- name    : NotMicrocrypt.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:16.631951+00:00
-- url     : https://prove2.me/theorems/94aa46aa-255d-51ac-941a-ec897edf19fd
-- title:
--   Lemma 5.3 — maximum likelihood with approximate likelihoods: $\Pr[H^2(P_k,P_h)>\gamma]\le4sN^s\eta+\sqrt2Me^{-s\gamma/2}+\xi$
-- statement:
--   Let $J$ be a nonempty finite linearly ordered set with $|J|\le M$. For each $j$, let $P_j$ be a distribution on a set of size $N$, with numbers $\tilde P_j(z)\in[0,1]$ satisfying $|\tilde P_j(z)-P_j(z)|\le\eta$, where $\eta>0$. Let $s\ge1$, and let the law $\mu$ of $Z=(Z_1,\dots,Z_s)$ satisfy $\mathrm{TV}(\mu,P_k^{\otimes s})\le\xi$ for some $k\in J$. Let $h(Z)$ be the first, in the order of $J$, maximizer of $\prod_i\tilde P_j(Z_i)$.
--
--   Then for $0<\gamma<2$:
--   $$\Pr[H^2(P_k,P_h)>\gamma]\le4sN^s\eta+\sqrt2Me^{-s\gamma/2}+\xi.\qquad(12)$$
--   In particular, this probability is at most $\beta$ for $0<\beta<1$ if $s\ge\frac2\gamma(\ln M+\ln\frac{3\sqrt2}\beta)$, $\eta\le\beta/(12sN^s)$ and $\xi\le\beta/3$ (13)-(15).
--
--   Differences from the source: none.
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 5.3, p. 18

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 5.3**, arXiv:2609.30253v1, p. 18. Let `J` be a nonempty finite ordered set with `|J| ≤ M`.
For each `j ∈ J` let `P_j` be a probability distribution on a set of size `N`, and let numbers
`P̃_j(z) ∈ [0, 1]` satisfy `|P̃_j(z) − P_j(z)| ≤ η` for every `j, z`, where `η > 0`. Let `s ≥ 1`, and
suppose the joint distribution `μ` of `Z = (Z_1, …, Z_s)` is within total variation distance `ξ`
of `P_k^{⊗s}` for some `k ∈ J`. Let `h(Z)` be the lexicographically first maximizer of
`Π_{i=1}^s P̃_j(Z_i)` over `j ∈ J`. For `0 < γ < 2`,
`Pr[H²(P_k, P_h) > γ] ≤ 4sN^sη + √2 M e^{−sγ/2} + ξ` (12). In particular, this probability is at
most `β` for `0 < β < 1` if `s ≥ (2/γ)(ln M + ln(3√2/β))` (13), `η ≤ β/(12sN^s)` (14),
`ξ ≤ β/3` (15). -/
theorem lemma_5_3 {J Ω : Type} [Fintype J] [LinearOrder J] [Nonempty J] [Fintype Ω]
    (M N : ℕ) (hM : Fintype.card J ≤ M) (hN : Fintype.card Ω = N)
    (P Pt : J → Ω → ℝ) (hP : ∀ j, IsDist (P j)) (hPt : ∀ j z, 0 ≤ Pt j z ∧ Pt j z ≤ 1)
    (η : ℝ) (hη : 0 < η) (hPtP : ∀ j z, |Pt j z - P j z| ≤ η)
    (s : ℕ) (hs : 1 ≤ s) (μ : (Fin s → Ω) → ℝ) (hμ : IsDist μ) (k : J) (ξ : ℝ)
    (hξ : tv μ (prodDist (P k) s) ≤ ξ) :
    (∀ γ : ℝ, 0 < γ → γ < 2 →
      ∑ z, μ z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then 1 else 0)
        ≤ 4 * s * (N : ℝ) ^ s * η + Real.sqrt 2 * M * Real.exp (-(s * γ / 2)) + ξ) ∧
    (∀ γ β : ℝ, 0 < γ → γ < 2 → 0 < β → β < 1 →
      (s : ℝ) ≥ (2 / γ) * (Real.log M + Real.log (3 * Real.sqrt 2 / β)) →
      η ≤ β / (12 * s * (N : ℝ) ^ s) → ξ ≤ β / 3 →
      ∑ z, μ z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then 1 else 0)
        ≤ β) := by sorry

end NotMicrocrypt
