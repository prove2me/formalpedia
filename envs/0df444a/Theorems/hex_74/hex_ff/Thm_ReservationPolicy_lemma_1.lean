-- Prove2me | Theorems.hex_74.hex_ff.Thm_ReservationPolicy_lemma_1
-- name    : ReservationPolicy.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-10-30T20:26:34.334791+00:00
-- url     : https://prove2.me/theorems/74ff8b5e-877b-44c9-a7a8-5b28a0ea3012
-- title:
--   Lemma 1 — a transfer raises type-$x$ effort and lowers type-$y$ effort (corrected: effort and $z$ domains)
-- statement:
--   Let the parameters satisfy the standing assumptions, let $b$ be the outcome without the policy, and let $o$ be an equilibrium under a transfer of $s>0$ seats. Then
--   $$
--   e_{x,s}>e_x^*,\qquad e_{y,s}<e_y^*.
--   $$
--   The policy raises the stakes for type $x$ and lowers them for type $y$.
--
--   Differences from the source:
--   - correction: effort e ∈ [0,1], with k > 1/4 said to keep it feasible (p.8) → effort e ≥ 0, no upper bound; reason: k = 1/3, ϕ = 1/2, α = 1/25, z = 1/5 meets every assumption and gives e*ₓ = 1740/1589 > 1, so the cap would make the closed forms false
--   - correction: d ∈ (0,1), said to be equivalent to 4kα(1−ϕ²)/((8k−1)(4k−ϕ²)) < z < 1/2 (p.9) → the z-interval alone, with no bound on d (Params.Valid); reason: the two are not equivalent: k = 1, ϕ = 1/2, α = 1/2, z = 7/100 is in the interval with d* = 3427/3300 > 1; the interval is what the proof of Proposition 1 uses (p.35) and contains the region d* ∈ (0,1)
--   - reading: each student maximizes a payoff written with the linear probability (4), the model keeping probabilities between 0 and 1 (p.9) → the true probability is used, and a best response ranges over the efforts e ≥ 0 at which it lies in (0,1), which is where (4) holds; equilibrium probabilities lie in (0,1); reason: these equilibria are exactly the paper's first-order solutions; against all e ≥ 0 they can fail to be best responses (k = 1, ϕ = 1/2, α = 1/2, z = 7/100: effort 0 pays 0 to type y, the interior effort pays −8029/2722500)
--   - generalization: a small transfer → every s > 0 with an equilibrium; reason: the proof uses only s > 0 and k > 1/4
-- source:
--   Bao, Ni & Singh, Educational Inequality and Reservation Policy in Developing Markets, SSRN 3772113 (May 30, 2023), Lemma 1, p.20

import Mathlib
import Definitions.hex_bd.hex_6f.Def_ReservationPolicy_Params_Valid
import Definitions.hex_86.hex_21.Def_ReservationPolicy_IsInvestCandidate
import Definitions.hex_d3.hex_d9.Def_ReservationPolicy_IsPolicyEq

namespace ReservationPolicy

/-- **Lemma 1.** A transfer `s > 0` increases type-`x` effort and decreases type-`y` effort. Bao, Ni &
Singh, SSRN 3772113 (May 30, 2023), Lemma 1, p.20 (PDF 20), with its proof, p.39. -/
theorem lemma_1 (P : Params) (hP : P.Valid) (b : Benchmark) (hb : IsInvestCandidate P b)
    (s : ℝ) (hs : 0 < s) (o : PolicyOutcome) (ho : IsPolicyEq P b s o) :
    b.ex < o.ex ∧ o.ey < b.ey := by sorry

end ReservationPolicy
