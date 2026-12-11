-- Prove2me | Theorems.hex_52.hex_fe.Thm_FiniteEnergyPlane_tendstoUniformlyOn_comp_of_injOn
-- name    : FiniteEnergyPlane.tendstoUniformlyOn_comp_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:46:29.983429+00:00
-- url     : https://prove2.me/theorems/52fe4670-9aa2-5df0-a65a-fa91e81491f6
-- title:
--   Uniform convergence passes through a continuous injective map on a compact set
-- statement:
--   Let $\alpha,\beta,\gamma$ be metric spaces, $K\subset\alpha$ compact, $e:\alpha\to\beta$ continuous and injective on $K$, and $E:\alpha\to\gamma$ continuous on $K$. Let $a_i,b:X\to\alpha$ (indexed along a filter $l$) satisfy $a_i(x),b(x)\in K$ for $x\in S$. If $e\circ a_i\to e\circ b$ uniformly on $S$ along $l$, then $E\circ a_i\to E\circ b$ uniformly on $S$ along $l$.
--
--   Role: transports uniform convergence of curves in an embedded compact set back to the parameter space and on to any continuous function of the parameter.
--
--   **Formalization Note** Uniform convergence is `TendstoUniformlyOn (fun i x => e (a i x)) (fun x => e (b x)) l S`; the hypotheses on values are `∀ i, ∀ x ∈ S, a i x ∈ K` and `∀ x ∈ S, b x ∈ K`.
-- source:
--   Elementary topology of compact metric spaces

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform convergence through an injective map on a compact set. Let `e` be continuous and injective on a
compact set `K` of a metric space and `E` continuous on `K`. If maps `a i, b` take values in `K` on `S` and
`e ∘ a i → e ∘ b` uniformly on `S`, then `E ∘ a i → E ∘ b` uniformly on `S`. -/
theorem tendstoUniformlyOn_comp_of_injOn {α β γ ι X : Type*} [MetricSpace α] [MetricSpace β]
    [MetricSpace γ] {e : α → β} {E : α → γ} {K : Set α} (hK : IsCompact K)
    (he : ContinuousOn e K) (hinj : InjOn e K) (hE : ContinuousOn E K)
    {S : Set X} {l : Filter ι} {a : ι → X → α} {b : X → α}
    (ha : ∀ i, ∀ x ∈ S, a i x ∈ K) (hb : ∀ x ∈ S, b x ∈ K)
    (hconv : TendstoUniformlyOn (fun i x => e (a i x)) (fun x => e (b x)) l S) :
    TendstoUniformlyOn (fun i x => E (a i x)) (fun x => E (b x)) l S := by
  sorry

end FiniteEnergyPlane
