-- Prove2me | Theorems.hex_be.hex_a2.Thm_OLOBidRobust_lemma_3
-- name    : OLOBidRobust.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:13.034487+00:00
-- url     : https://prove2.me/theorems/bea21199-2cec-53c4-942b-43b6d1aece98
-- title:
--   Lemma 3 — with probability ≥ 1 − δ, ‖F − F̂_t‖∞ ≤ 2α, F̂_t ≥ F and (8) (corrected: first branch of (8) is min{α(t, δ), 1})
-- statement:
--   Lemma 3. Let $F$ be absolutely continuous on $[0,1]$, $\delta\in(0,1)$, $t\ge1$, $\alpha(t,\delta)=\sqrt{\log(2/\delta)/(2t)}+1/(2t)$, and $V_1,\dots,V_t$ i.i.d. with CDF $F$. With probability at least $1-\delta$ the samples are distinct and in $(0,1)$ and $\hat F_t$ of (7) satisfies: (1) $|F(x)-\hat F_t(x)|\le2\alpha(t,\delta)$ for all $x\in[0,1]$; (2) $\hat F_t(x)\ge F(x)$ for all $x\in[0,1]$; (3) $\hat F_t(\hat F_t^-(x))=\min\{\alpha(t,\delta),1\}$ for $x\in[0,\alpha(t,\delta)]$ and $=x$ for $x\in[\alpha(t,\delta),1]$ (8).
--
--   Differences from the source:
--   - correction: (8): F̂_t(F̂_t⁻(x)) = α(t, δ) for x ∈ [0, α(t, δ)] → = min {α(t, δ), 1}; reason: false as printed when α(t, δ) > 1, which happens for t = 1 and every δ ∈ (0,1) (α(1, δ) ≥ √(log 2/2) + 1/2 > 1): e.g. t = 1, δ = 0.1 gives α = √(log 20 / 2) + 1/2 ≈ 1.72, so F̂_1 ≡ 1 on [0,1] and F̂_1(F̂_1⁻(x)) = 1 ≠ α; identical to the printed (8) whenever α(t, δ) ≤ 1; excluded case: none (the corrected value covers α > 1)
--   - generalization: the event of items 1-3 (samples distinct in (0,1) assumed w.l.o.g., p. 15) → the event G also guarantees SamplesGood V (distinct samples in (0,1)); reason: a probability-one event for absolutely continuous F; it identifies F̂_t with the paper's construction
--   - encoding: 'with probability 1 − δ' → ∃ measurable G ⊆ ℝ^t with μ^{⊗t}(G) ≥ 1 − δ on which the items hold; reason: the DKW bound gives probability at least 1 − δ
--   - encoding: ‖F − F̂_t‖_∞ ≤ 2α(t, δ) → |F(x) − F̂_t(x)| ≤ 2α(t, δ) for every x ∈ [0,1]; reason: the same condition
--   - encoding: F̂_t on [0,1], F̃_t for distinct samples in (0,1) → hatF is 0 below 0 and 1 above 1; tildeF is the uniform CDF on degenerate samples; reason: only [0,1] and good samples are used; G excludes the degenerate samples
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Lemma 3, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_3c.hex_77.Def_OLOBidRobust_Unknown

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Lemma 3, arXiv:2602.12253v2, p. 16 (PDF 18), with the boundary value of (8) corrected to
`min {α(t, δ), 1}`. Let `F = cdf μ` be absolutely continuous on `[0, 1]`, `δ ∈ (0, 1)`, `t ≥ 1`, and
`V_1, …, V_t` i.i.d. with law `μ`. With probability at least `1 − δ` (an event `G` of the product
measure), the samples are distinct and in `(0, 1)`, and `F̂_t` of (7) with `α = α(t, δ)` satisfies
1. `|F(x) − F̂_t(x)| ≤ 2 α(t, δ)` for all `x ∈ [0, 1]`;
2. `F̂_t(x) ≥ F(x)` for all `x ∈ [0, 1]`;
3. (8): `F̂_t(F̂_t⁻(x)) = min {α(t, δ), 1}` for `x ∈ [0, α(t, δ)]` and `= x` for `x ∈ [α(t, δ), 1]`. -/
theorem lemma_3 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : Set (Fin t → ℝ), MeasurableSet G ∧
      ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin t => μ) G ∧
      ∀ V ∈ G, SamplesGood V ∧
        (∀ x ∈ Icc (0 : ℝ) 1, |cdf μ x - hatF V (alpha t δ) x| ≤ 2 * alpha t δ) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, cdf μ x ≤ hatF V (alpha t δ) x) ∧
        (∀ x ∈ Icc (0 : ℝ) (alpha t δ),
          hatF V (alpha t δ) (genInv (hatF V (alpha t δ)) x) = min (alpha t δ) 1) ∧
        (∀ x ∈ Icc (alpha t δ) 1,
          hatF V (alpha t δ) (genInv (hatF V (alpha t δ)) x) = x) := by sorry

end OLOBidRobust
