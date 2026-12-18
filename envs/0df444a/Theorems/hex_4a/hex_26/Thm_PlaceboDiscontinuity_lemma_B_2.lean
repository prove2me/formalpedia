-- Prove2me | Theorems.hex_4a.hex_26.Thm_PlaceboDiscontinuity_lemma_B_2
-- name    : PlaceboDiscontinuity.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:00.85109+00:00
-- url     : https://prove2.me/theorems/4a269694-239d-5682-9d20-15b82a1e3ef7
-- title:
--   Lemma B.2 — mixture representations under Lemma B.1
-- statement:
--   Lemma B.2 (p. 42). If Lemma B.1(a),(b) hold, then for all $d\in\mathcal D(\epsilon)$, $z\in\mathcal Z(\epsilon)$: $P(y\mid d,z)=\int P(y\mid d,u)\,dP(u\mid d,z)$ and $P(w\mid d,z)=\int P(w\mid d,u)\,dP(u\mid d,z)$.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
-- source:
--   arXiv:2507.12693v2, Lemma B.2, p. 42

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma B.2 (towards factuals, p. 42). Lemma B.1 implies, for all `d ∈ D(ε)` and `z ∈ Z(ε)`,
`P(y | d, z) = ∫ P(y | d, u) dP(u | d, z)` and `P(w | d, z) = ∫ P(w | d, u) dP(u | d, z)`. -/
theorem lemma_B_2 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (hB1a : M.YIndepZ ε Zε)
    (hB1b : M.WIndepZ ε Zε) :
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε,
      M.lawY_DZ d z = (M.uGivenDZ (d, z)).bind (M.lawY_DU d) ∧
      M.lawW_DZ d z = (M.uGivenDZ (d, z)).bind (M.lawW_DU d) := by sorry

end PlaceboDiscontinuity
