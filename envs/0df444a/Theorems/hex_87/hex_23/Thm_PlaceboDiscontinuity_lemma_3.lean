-- Prove2me | Theorems.hex_87.hex_23.Thm_PlaceboDiscontinuity_lemma_3
-- name    : PlaceboDiscontinuity.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:47.354559+00:00
-- url     : https://prove2.me/theorems/8723d40c-dea0-5f76-9f80-abc5bc69b91e
-- title:
--   Lemma 3 — structural bridges solve the observed-data bridge equations on both sides
-- statement:
--   Lemma 3 (p. 17). If Lemma 1(a),(b) hold and $E[Y\mid D=d,Z=z]$ exists on $\mathcal D(\epsilon)\times\mathcal Z(\epsilon)$, then every right bridge $h_+$ of Assumption 5 satisfies $E[Y\mid D=d,Z=z]=\int h_+(d-d^*,w)\,dP(w\mid D=d,Z=z)$ for all $d\in\mathcal D_+(\epsilon)$, $z\in\mathcal Z(\epsilon)$, and every left bridge $h_-$ the analogous equation for all $d\in\mathcal D_-(\epsilon)$.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - encoding: bounded solution h₊ (h₋) of Assumption 5 → a measurable h bounded for t ∈ (0, ε) (resp. (−ε, 0)), the equation holding almost surely under the law of U given D = d; reason: measurability is needed for the integrals; the bound and the almost-sure quantifier are those of Assumption 5
--   - encoding: E[Y | D = d, Z = z] → Y integrable given D = d, Z = z for d ∈ D(ε), z ∈ Z(ε); reason: the expectation is presupposed; this only excludes undefined cases
-- source:
--   arXiv:2507.12693v2, Lemma 3, p. 17

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma 3 (factuals I, p. 17). Lemma 1 and Assumption 5 imply that any right bridge `h₊` also
solves `E[Y | D = d, Z = z] = ∫ h₊(d − d*, w) dP(w | D = d, Z = z)` for all `d ∈ D₊(ε)`,
`z ∈ Z(ε)`, and any left bridge `h₋` the analogous equation for all `d ∈ D₋(ε)`. -/
theorem lemma_3 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h1a : M.YIndepZ ε Zε)
    (h1b : M.WIndepDZ ε Zε) (hint : M.ObsIntegrable ε Zε) :
    (∀ hp : ℝ → 𝒲 → ℝ, M.IsBridgePlus ε hp →
      ∀ d ∈ Dplus M.dstar ε, ∀ z ∈ Zε,
        M.EY_DZ d z = ∫ w, hp (d - M.dstar) w ∂(M.lawW_DZ d z)) ∧
    (∀ hm : ℝ → 𝒲 → ℝ, M.IsBridgeMinus ε hm →
      ∀ d ∈ Dminus M.dstar ε, ∀ z ∈ Zε,
        M.EY_DZ d z = ∫ w, hm (d - M.dstar) w ∂(M.lawW_DZ d z)) := by sorry

end PlaceboDiscontinuity
