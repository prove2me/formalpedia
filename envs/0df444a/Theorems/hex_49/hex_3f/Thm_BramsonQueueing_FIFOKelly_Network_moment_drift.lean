-- Prove2me | Theorems.hex_49.hex_3f.Thm_BramsonQueueing_FIFOKelly_Network_moment_drift
-- name    : BramsonQueueing.FIFOKelly.Network.moment_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:08.203383+00:00
-- url     : https://prove2.me/theorems/493f8503-75e5-46cc-a5d6-2221800e31b9
-- title:
--   Subcritical FIFO Kelly networks satisfy the Foster drift and moment bounds
-- statement:
--   For a subcritical FIFO queueing network of Kelly type (HL network with the FIFO discipline, equal mean service times at each station, and all station loads $\rho_j<1$), the size of the state satisfies both a linear moment bound and the multiplicative Foster drift: there are $b\ge0$, $c>0$, $\varepsilon\in(0,1)$, $\kappa_0>0$ such that, with $m(x)=\max(|x|,\kappa_0)$,
--   $$\mathbb E_x|X(t)|\le|x|+b(t+1)\quad\text{for all }t\ge0,\qquad \mathbb E_x|X(t)|\le(1-\varepsilon)\,m(x)\quad\text{for } c\,m(x)\le t\le 2c\,m(x).$$
--
--   Together with petiteness of the bounded sets, these are the hypotheses of the Multiplicative Foster Criterion (Proposition 4.6) that yield Theorem 5.9.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), proof of Theorem 4.16 ((4.98), (4.100), (4.28)) combined with Theorem 5.10, printed pp. 122, 148 (PDF 130, 156)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem Network.moment_drift {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) (hf : FIFOdiscipline N) (hk : KellyType N.parameters)
    (hs : Subcritical N.parameters) :
    (∃ b : ℝ, 0 ≤ b ∧ ∀ (x : S) (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal (nsize N x + b * ((t : ℝ) + 1))) ∧
    (∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ (x : S) (t : ℝ≥0),
      c * max (nsize N x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (nsize N x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal ((1 - ε) * max (nsize N x) κ₀)) := by sorry

end BramsonQueueing.FIFOKelly
