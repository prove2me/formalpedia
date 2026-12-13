-- Prove2me | Theorems.hex_b9.hex_45.Thm_ElliottHalberstam_sum_card_classes_le
-- name    : ElliottHalberstam.sum_card_classes_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:29:26.169373+00:00
-- url     : https://prove2.me/theorems/b9458f2e-ebf2-5bc0-b67e-b17fa5f8feaf
-- title:
--   Pair counting: Σ_{q ≤ Q} #{m ∈ M : f(m) ≡ a_q (mod q)} ≤ Q(T + 1) + (2/T) Σ d(f(m′) − f(m))
-- statement:
--   Let $M$ be a finite set of natural numbers, $f : \mathbb{N} \to \mathbb{N}$ injective on $M$, $Q \in \mathbb{N}$, a residue class $a_q \in \mathbb{Z}/q\mathbb{Z}$ for each $q$, and $T > 0$. Then
--   $$\sum_{q=1}^{Q} \#\{m \in M : f(m) \equiv a_q \pmod q\} \le Q\,(T + 1) + \frac{2}{T} \sum_{(m, m') \in M \times M} d\big(f(m') \dot- f(m)\big),$$
--   where $d$ is the divisor function and $\dot-$ is truncated subtraction on $\mathbb{N}$ (so only pairs with $f(m) < f(m')$ contribute; $d(0) = 0$).
--
--   _Role:_ the counting device that bounds the contribution of proper prime powers in residue classes on average over $q$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PowerClasses.lean#L38-L92

import Mathlib

open Finset

theorem ElliottHalberstam.sum_card_classes_le {M : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f M) (Q : ℕ)
    (a : ∀ q : ℕ, ZMod q) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (#{m ∈ M | ((f m : ℕ) : ZMod q) = a q} : ℝ) ≤
      Q * (T + 1) + 2 * ((∑ p ∈ M ×ˢ M, #(f p.2 - f p.1).divisors : ℕ) : ℝ) / T := by sorry
