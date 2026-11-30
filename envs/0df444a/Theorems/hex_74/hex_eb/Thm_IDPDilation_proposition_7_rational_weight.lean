-- Prove2me | Theorems.hex_74.hex_eb.Thm_IDPDilation_proposition_7_rational_weight
-- name    : IDPDilation.proposition_7_rational_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:48:36.535816+00:00
-- url     : https://prove2.me/theorems/74ebb233-95d4-5984-8613-6852ace236cd
-- title:
--   Proposition 7: an integral point $\lambda z_A+(1-\lambda)z_B$ forces $\lambda=\frac{k-p}k$ with $k\mid z_B-z_A$
-- statement:
--   Let $z_A\ne z_B\in\mathbb Z^m$ and $0<\lambda<1$ be such that the point $z^*=\lambda z_A+(1-\lambda)z_B$ is integral. Then there are coprime positive integers $p<k$ with
--
--   $$\lambda=\frac{k-p}{k},$$
--
--   and $k$ divides every coordinate of $z_B-z_A$, i.e. $b:=\frac1k(z_B-z_A)\in\mathbb Z^m$.
--
--   This is the reduction in the proof of Proposition 7 of Ligthart: 'For $z^*$ to be integral, it must hold that $\lambda(z_A-z_B)\in\mathbb Z^m$. Therefore, by excluding the trivial cases where $z_A=z_B$ or $\lambda\in\{0,1\}$, we find that $\lambda$ is equal to a rational number $\frac{k-p}{k}$ for coprime integers $p$ and $k$ satisfying $0<p<k$. The fact that $p$ and $k$ are coprime implies that $b:=\frac1k(z_B-z_A)\in\mathbb Z^m$ is integral.' It reduces convex extensibility along a line to the $k$-fold decomposition of Observation 5.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Proposition 7, p. 7: 'For z* to be integral, it must hold that λ(zA − zB) in Z^m. Therefore, by excluding the trivial cases where zA = zB or λ in {0, 1}, we find that λ is equal to a rational number (k−p)/k for coprime integers p and k satisfying 0 < p < k. The fact that p and k are coprime implies that b := (1/k)(zB − zA) in Z^m is integral.'

import Mathlib

namespace IDPDilation

theorem proposition_7_rational_weight {m : ℕ} (zA zB : Fin m → ℤ) (hne : zA ≠ zB) (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1)
    (hint : ∀ i, ∃ t : ℤ, lam * (zA i : ℝ) + (1 - lam) * (zB i : ℝ) = t) :
    ∃ p k : ℕ, Nat.Coprime p k ∧ 0 < p ∧ p < k ∧ lam = ((k - p : ℕ) : ℝ) / k ∧
      ∀ i, (k : ℤ) ∣ zB i - zA i := by
  sorry

end IDPDilation
