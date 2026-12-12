-- Prove2me | Theorems.hex_b9.hex_69.Thm_OfflineStochMatch_Attenuation_side_int_two
-- name    : OfflineStochMatch.Attenuation.side_int_two
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T13:54:05.574425+00:00
-- url     : https://prove2.me/theorems/b969b170-5ede-5dc1-ad95-f75f13915aa5
-- title:
--   Patience two with fractional activity probabilities — integrated Poisson lower bound
-- statement:
--   Let $D$ be a finite set of edges. Let $p_i,y_i$ be numbers in $[0,1]$ and let $K,L$ lie in $[0,1]$ with
--
--   $$\sum_{i\in D}p_i y_i\le K,\qquad \sum_{i\in D}y_i\le K+L.$$
--
--   Take either $a(z)=e^{-z/2}$ or $a(z)=1-z/2$. For a fixed $x\in[0,1]$, each edge independently gives a successful probe with probability $xy_i a(p_i y_i)p_i$, a failed probe with probability $xy_i a(p_i y_i)(1-p_i)$, and no probe otherwise. Write $S(x)$ for the probability of no successful probe and at most one failed probe. Then
--
--   $$\int_0^1 e^{-x(K+L)}(1+xL)\,dx\ \le\ \int_0^1 S(x)\,dx.$$
--
--   This gives the one-sided estimate for patience two, even when successful and unsuccessful probes originate on the same edges. The graph enters only through the set of incident edges other than the tested edge. The bound also permits the total unattenuated failure mass to exceed $L$.
--
--   **Formalization Note** The right side sums over all subsets of failed edges of size less than two. Nonnegativity of $K$ follows from the first budget inequality.
-- source:
--   New auxiliary result for Brubach et al., https://arxiv.org/pdf/2106.06892v3, Theorem 1, Eq. (7) on p. 10 and the one-sided probability on p. 11. This is the patience-two case of Prove2Me side_int_one (0b8364a0-8812-50e9-9a94-3f0b282c2697) in finite-set form, using sideProb_eq_sum. It treats fractional activity directly.

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting

namespace OfflineStochMatch.Attenuation

theorem side_int_two {ι : Type} [DecidableEq ι] (D : Finset ι) (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (aT : ℝ → ℝ) (ha : aT = expAtt (1/2) ∨ aT = linAtt (1/2))
    (K L : ℝ) (hK : K ≤ 1) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hY : ∑ i ∈ D, y i ≤ K+L) (hk : ∑ i ∈ D, p i * y i ≤ K) :
    (∫ x in (0:ℝ)..1, Real.exp (-(x*(K+L))) * (1+x*L)) ≤
      ∫ x in (0:ℝ)..1, ∑ F ∈ D.powerset.filter (fun F => F.card < 2),
        (∏ i ∈ F, x * y i * aT (p i*y i) * (1-p i)) *
          ∏ i ∈ D \ F, (1 - x * y i * aT (p i*y i)) := by sorry

end OfflineStochMatch.Attenuation
