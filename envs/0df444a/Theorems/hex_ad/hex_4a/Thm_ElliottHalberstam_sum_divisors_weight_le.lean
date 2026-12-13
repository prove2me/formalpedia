-- Prove2me | Theorems.hex_ad.hex_4a.Thm_ElliottHalberstam_sum_divisors_weight_le
-- name    : ElliottHalberstam.sum_divisors_weight_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:46:51.01081+00:00
-- url     : https://prove2.me/theorems/ad4a4c0a-ab68-532f-9f95-13d0b4e05b71
-- title:
--   Interchanging moduli q ≤ Q and their divisors d ≥ 2
-- statement:
--   For $Q \in \mathbb{N}$ and non-negative $P : \mathbb{N} \to \mathbb{R}$,
--   $$\sum_{q=1}^{Q}\frac{1}{\varphi(q)}\sum_{\substack{d\mid q\\ d\ge2}}P(d) \le \Big(\sum_{k=1}^{Q}\frac1{\varphi(k)}\Big)\sum_{d=2}^{Q}\frac{P(d)}{\varphi(d)} .$$
--
--   _Role:_ the interchange step in the reduction to primitive characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Conductor.lean#L94-L119

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.sum_divisors_weight_le (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ * P d := by sorry
