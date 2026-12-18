-- Prove2me | Theorems.hex_4d.hex_ea.Thm_CalibMechDesign_quotaOccupationAccounting
-- name    : CalibMechDesign.quotaOccupationAccounting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:21:37.300144+00:00
-- url     : https://prove2.me/theorems/4deafd3b-0d90-5e57-b7ab-c4a4e4660250
-- title:
--   Finite-horizon occupation under arbitrary reports and exit
-- statement:
--   In the growing-block quota mechanism let $c_T$ be the expected fraction of dates at which participation has continued through the previous date. Let $B_T(t,j)$ be the average joint mass on true type $t$ and effective report $j$ before exit. Then
--   $$\left|\sum_j B_T(t,j)-c_T f(t)\right|\le T^{-1},\qquad
--   \left|\sum_t B_T(t,j)-c_T f(j)\right|\le (2\lfloor\sqrt T\rfloor+2)/T.$$
--   For every test payoff $g$, expected average utility equals the outside payoff plus the sum of $B_T(t,j)$ times the expected gain from rule $r_j$ over the outside allocation for type $t$. These identities hold for every behavioral response.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, (C.40)–(C.50), pp. 56–59. Finite-horizon accounting with fractional quotas and permanent exit.

import Definitions.hex_10.hex_84.Def_CalibMechDesign_QuotaPlay
import Theorems.hex_39.hex_ac.Thm_CalibMechDesign_prefixStatisticExpectation
open CalibMechDesign CalibMechDesign.QuotaPlay MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped ENNReal
open Classical

theorem CalibMechDesign.quotaOccupationAccounting {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (z : Θ) (a0 : A)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (hd : ∀ (x : ℕ → Θ) (n : ℕ) (j : Θ), |(∑ t ∈ range n, D t (fun i => x i.val) j)-n*f j| ≤ 2*(n.sqrt:ℝ)+1)
    (R : Θ → A → ℝ) (hR : ∀ j, R j ∈ stdSimplex ℝ A) :
    let φ := mechanism z a0 D R
    φ.IsMarkov ∧ ∀ (st : AgentStrategy Θ Θ A), st.IsValid → ∀ T : ℕ, 0 < T →
      let B (t j : Θ) := QuotaPlay.mean f a0 φ st (fun n h r => if r.1 = t then weight z D n (pubHist h) r.2.1 j else 0) T
      let c := QuotaPlay.mean f a0 φ st (fun _ h _ => if Live (pubHist h) then 1 else 0) T
      c ∈ Set.Icc (0:ℝ) 1 ∧ (∀ t j, 0 ≤ B t j) ∧ (∀ t, |(∑ j, B t j) - c*f t| ≤ 1/(T:ℝ)) ∧
      (∀ j, |(∑ t, B t j) - c*f j| ≤ (1/(T:ℝ))*(2*(T.sqrt:ℝ)+2)) ∧
      ∀ g : A → Θ → ℝ, avgPayoff (Measure.dirac ()) f a0 (fun a t _ => g a t) φ st T =
        (∑ t, f t * g a0 t) + ∑ t, ∑ j, B t j * (∑ a, R j a * g a t - g a0 t) := by sorry
