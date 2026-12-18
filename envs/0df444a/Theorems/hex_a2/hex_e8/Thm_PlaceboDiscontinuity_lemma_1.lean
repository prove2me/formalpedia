-- Prove2me | Theorems.hex_a2.hex_e8.Thm_PlaceboDiscontinuity_lemma_1
-- name    : PlaceboDiscontinuity.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:45.903741+00:00
-- url     : https://prove2.me/theorems/a2e84d69-aaaf-5c50-bf6f-47b7ca0e01d6
-- title:
--   Lemma 1 — necessary independences Y ⫫ Z | D,U, W ⫫ (D,Z) | U, and A ⫫ U | D under Assumption 3
-- statement:
--   Lemma 1 (p. 12). Under Assumption 2 (for the standing $\epsilon>0$ and placebo support $\mathcal Z(\epsilon)$), for all $d\in\mathcal D(\epsilon)$ and $z\in\mathcal Z(\epsilon)$: (a) $Y\perp\!\!\!\perp Z\mid D,U$; (b) $W\perp\!\!\!\perp (D,Z)\mid U$; and if also Assumption 3 holds, (c) $A\perp\!\!\!\perp U\mid D$.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
--   - reading: Assumption 3: η_a ⫫ (η_y, U) | D = d → for every u, the law of (η_y, η_a) given D = d, U = u is the product of the law of η_y given D = d, U = u and the law of η_a given D = d; reason: the pointwise form of the independence, used for each U = u in Lemma 1c and step (II) of the proof of Lemma 2 (p. 35)
-- source:
--   arXiv:2507.12693v2, Lemma 1, p. 12

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma 1 (necessary independences, p. 12). Assumption 2 implies, for every `d ∈ D(ε)` and
`z ∈ Z(ε)`: (a) `Y ⫫ Z | D, U`; (b) `W ⫫ (D, Z) | U`; and additionally under Assumption 3,
(c) `A ⫫ U | D`. -/
theorem lemma_1 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h2 : M.Assumption2 ε Zε) :
    (M.YIndepZ ε Zε ∧ M.WIndepDZ ε Zε) ∧ (M.Assumption3 ε → M.AIndepU ε) := by sorry

end PlaceboDiscontinuity
