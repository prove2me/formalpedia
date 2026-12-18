-- Prove2me | Theorems.hex_b1.hex_50.Thm_MoriSovereignty_claim_4_thm_4_affine_social_coordinate
-- name    : MoriSovereignty.claim_4_thm_4_affine_social_coordinate
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:03.159277+00:00
-- url     : https://prove2.me/theorems/b1509d36-5a6f-5276-93af-df7de0c8173f
-- title:
--   Claim 4 (proof of Theorem 4) — $z_0(\beta z + (1-\beta) z') = \beta z_0(z) + (1-\beta) z_0(z')$ on $Z$
-- statement:
--   In the setting of the sufficiency proof of Theorem 4: for every $z, z' \in Z$ and $\beta \in [0,1]$, $z_0(\beta z + (1-\beta) z') = \beta z_0(z) + (1-\beta) z_0(z')$, where $z_0(\cdot)$ is the map of Claim 3. Equivalently: if $(z_0, z), (z'_0, z') \in \hat Z$, then $\beta z + (1-\beta) z'$ has a social coordinate in $\hat Z$, and every such coordinate equals $\beta z_0 + (1-\beta) z'_0$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: countably additive nonatomic probability measure π on Σ → a Mathlib probability Measure with IsNonatomic (every measurable set of positive measure has a measurable subset of strictly smaller positive measure); reason: the standard meaning used by Lyapunov and Dubins–Spanier (pp. 33–34); Mathlib measures are countably additive
--   - encoding: acts F = Σ-measurable maps S → X; preferences ≿ ⊆ F × F; X, X_{-i} with product σ-algebras → ActPref on all maps S → X, compared only on Measurable acts; MeasurableSpace.pi on X and X_{-i}; P^{f,i} = (π_i).map f; reason: the same acts, the same induced distributions
--   - reading: Claim stated inside the sufficiency proof of Theorem 4 → hypotheses of that proof: SEU-rational individuals and society, Definition 6 for each i, minimal self-interest and restricted sovereignty; reason: the claim refers to the proof's objects and assumptions (PDF p. 33)
--   - encoding: Z ⊆ ℝ^n, Ẑ ⊆ ℝ^{n+1} the ranges of π and π̂ = (π_0, π_1, …, π_n) → rangeZ π ⊆ ι → ℝ and rangeZhat π0 π ⊆ ℝ × (ι → ℝ), probabilities as ENNReal.toReal; reason: the same sets; probabilities are finite
--   - encoding: the function z_0(·) of Claim 3 → (z_0, z) ∈ Ẑ in place of z_0 = z_0(z); the conclusion asserts that βz + (1−β)z′ has a social coordinate and every such coordinate equals βz_0 + (1−β)z′_0; reason: no choice function; by Claim 3 the coordinate is unique, so the two forms agree
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Claim 4 (proof of Theorem 4), p. 33

import Mathlib
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

namespace MoriSovereignty

open MeasureTheory

/-- **Claim 4 (proof of Theorem 4)** (arXiv:2606.25904v2, Claim 4, p. 33). For every `z, z' ∈ Z` and
every `β ∈ [0, 1]`, `z_0(βz + (1 − β)z') = β z_0(z) + (1 − β) z_0(z')`.

**Formalization Note** Stated with the hypotheses of the sufficiency proof of Theorem 4 (p. 33).
The map `z_0(·)` of Claim 3 is encoded without a choice function: `z ∈ Z` with `z_0(z) = z_0` is
`(z_0, z) ∈ Ẑ`, and the conclusion says that `βz + (1 − β)z'` has a social coordinate and that every
social coordinate of it equals `β z_0 + (1 − β) z'_0`. -/
theorem claim_4_thm_4_affine_social_coordinate {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (hMI : ∀ i, MutualIndepActs (r i) (π i) i) (hMSI : MinimalSelfInterest r)
    (hRS : RestrictedSovereign r0 r π)
    (z z' : ι → ℝ) (z0 z0' : ℝ) (hz : (z0, z) ∈ rangeZhat π0 π) (hz' : (z0', z') ∈ rangeZhat π0 π)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∃ w0 : ℝ, (w0, β • z + (1 - β) • z') ∈ rangeZhat π0 π) ∧
      ∀ w0 : ℝ, (w0, β • z + (1 - β) • z') ∈ rangeZhat π0 π → w0 = β * z0 + (1 - β) * z0' := by sorry

end MoriSovereignty
