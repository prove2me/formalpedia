-- Prove2me | Theorems.hex_4d.hex_ef.Thm_PersuadeLearn_lemma_12
-- name    : PersuadeLearn.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:27.360712+00:00
-- url     : https://prove2.me/theorems/4def346e-faca-5baa-8a71-3cf356071ad0
-- title:
--   Lemma 12 — waiting one period gains at most a factor D
-- statement:
--   Let $\sigma$ represent the random walk on $\Gamma$, $\mu\in\Delta^*(\Gamma)$, $\nu$ the greedy measure of $\mu$, and $0<\delta\le1/D(\Gamma)$. Then $\delta g(\sigma\circ\mu)\le g(\mu)+\delta g(\sigma\circ(\mu-\nu))$.
--
--   Differences from the source:
--   - generalization: D(Γ) of (5) after renaming indices so that l ∈ (z_0, z_1] → index-free D(Γ): supremum over j with j − 1 ∈ Z and z_j < l, in [1, ∞]; reason: under the normalization j ≤ 0 ⟺ z_j < l, so it is the paper's D; grids without points on both sides of l are also covered
--   - reading: empty supremum in (5) (e.g. a = 0) → D = 1; reason: the supremum is empty there; D ≥ 1 is stated on p. 19
--   - encoding: δ ≤ 1/D(Γ), δ > 0 → 0 < δ and ENNReal.ofReal δ ≤ D(Γ)⁻¹ with D(Γ) ∈ [1, ∞]; reason: no junk value for an unbounded supremum
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ; reason: the walk never leaves Γ, so nothing depends on the values off Γ
--   - encoding: g(μ) := |ν| for the greedy measure ν of μ (p. 26) → g(μ) := sup{|λ| : λ ≤ μ, ∫x dλ ≥ l·|λ|}; reason: the greedy measure has maximal mass among feasible sub-measures (p. 12), so the two agree for every finite μ
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 12, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD
import Definitions.hex_45.hex_29.Def_PersuadeLearn_DeltaStar

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 12 (arXiv:2407.13964v1, Lemma 12, p. 27 (PDF 27)). For every `μ ∈ Δ*(Γ)` and every
`δ ≤ 1/D` (equation (5)), with `ν` the greedy measure of `μ` and `σ` the random-walk kernel,
`δ g(σ ∘ μ) ≤ g(μ) + δ g(σ ∘ (μ − ν))`.

**Formalization Note.** `δ > 0` (Section 4, p. 19) and `δ ≤ 1/D(Γ)` is
`ENNReal.ofReal δ ≤ D(Γ)⁻¹` with `D(Γ) ∈ [1, ∞]`. -/
theorem lemma_12 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) (hσ : IsRandomWalkKernel Γ σ) (μ : Measure Belief)
    (hμ : DeltaStar Γ μ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹)
    (ν : Measure Belief) (hν : IsGreedyMeasure l μ ν) :
    δ * greedyMass l (μ.bind σ) ≤
      greedyMass l μ + δ * greedyMass l ((μ - ν).bind σ) := by sorry

end PersuadeLearn
