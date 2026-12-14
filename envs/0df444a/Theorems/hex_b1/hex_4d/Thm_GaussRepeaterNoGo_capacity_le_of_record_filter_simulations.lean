-- Prove2me | Theorems.hex_b1.hex_4d.Thm_GaussRepeaterNoGo_capacity_le_of_record_filter_simulations
-- name    : GaussRepeaterNoGo.capacity_le_of_record_filter_simulations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:32:41.620513+00:00
-- url     : https://prove2.me/theorems/b14da0a5-5c0a-5cba-a38a-144b4e583b85
-- title:
--   Quantum capacity comparison from per-record filtered code simulations
-- statement:
--   Let $R$ and $S$ be bosonic instruments. Assume that every $(n,d,\delta)$ entanglement-transmission code for $R$ with $d>0$ and $0<\delta<1$ admits the following comparison on its forward records. There are a probability density $p(x)$ and integrable score $f(x)$ with average at least $1-\delta$, where $f$ is nonpositive on records of zero density. Almost everywhere, there are response vectors $a_i(x)$ in a real normed space with norm at most one and nonnegative filter weights $h_i(x)$ such that $\sum_i h_i(x)^2=d$ and
--   $$f(x)\le p(x)\left\|\frac1d\sum_i h_i(x)a_i(x)\right\|^2.$$
--   On each record with positive density, if the normalized unfiltered overlap has square at least $1-\varepsilon$, the unfiltered comparison yields an $(n,d,\varepsilon)$ code for $S$. Under these hypotheses, the operational quantum capacities obey
--   $$Q(R)\le Q(S).$$
--   The criterion permits the per-record comparison vectors and weights to be chosen without joint measurability; the probability and success score remain integrable.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 operational capacity comparison; https://arxiv.org/abs/quant-ph/9809010, forward classical communication

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)
open scoped ENNReal NNReal

namespace GaussRepeaterNoGo

theorem capacity_le_of_record_filter_simulations {N K L : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (S : (Fin L → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (simulate : ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → E) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode S n d ε)) :
    quantumCapacity R ≤ quantumCapacity S := by sorry

end GaussRepeaterNoGo
