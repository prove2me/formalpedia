-- Prove2me | Theorems.hex_93.hex_b6.Thm_SwitchingRegret_Dyadic_pi_update_preserving
-- name    : SwitchingRegret.Dyadic.pi_update_preserving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:22.177328+00:00
-- url     : https://prove2.me/theorems/93b661e4-2f8d-43e7-aea5-b07c6a9bc42f
-- title:
--   Resampling one coordinate of a finite product of probability measures
-- statement:
--   Let $\iota$ be a finite index set and let $\mu_i$ be probability measures on measurable spaces $\alpha_i$; write $\pi=\bigotimes_i\mu_i$ for the product measure on $\prod_i\alpha_i$. Fix a coordinate $i_0$, a probability space $(\beta,\nu)$, and a measurable map $\varphi:\alpha_{i_0}\times\beta\to\alpha_{i_0}$ that pushes $\mu_{i_0}\otimes\nu$ forward to $\mu_{i_0}$. Then the map
--   $$(\omega,b)\longmapsto \omega[i_0\mapsto \varphi(\omega_{i_0},b)]$$
--   which replaces the $i_0$-th coordinate of $\omega$ by $\varphi(\omega_{i_0},b)$, pushes $\pi\otimes\nu$ forward to $\pi$.
--
--   With $\varphi(a,b)=b$ and $\nu=\mu_{i_0}$ this says that resampling one coordinate independently preserves the product law; composing two such maps resamples a coordinate of a nested product. This is the formal device behind every "condition on everything except one fresh seed" step in the analysis of Algorithm 1.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.1 (independence of the per-epoch seeds used throughout the conditioning arguments)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem pi_update_preserving {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] (i0 : ι)
    (φ : α i0 × β → α i0) (hφ : MeasurePreserving φ ((μ i0).prod ν) (μ i0)) :
    MeasurePreserving (fun p : (∀ i, α i) × β => Function.update p.1 i0 (φ (p.1 i0, p.2)))
      ((Measure.pi μ).prod ν) (Measure.pi μ) := by sorry

end SwitchingRegret.Dyadic
