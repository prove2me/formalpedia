-- Prove2me | Theorems.hex_6d.hex_fe.Thm_MarkovScattering_ParticleRootMass_survey_spatialWilson_tendsto_maxwellJoint
-- name    : MarkovScattering.ParticleRootMass.survey_spatialWilson_tendsto_maxwellJoint
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T05:23:04.131396+00:00
-- url     : https://prove2.me/theorems/6dfe245f-7e6d-5f19-9a6d-f3a7362d3c2b
-- title:
--   A measured electron–photon line from a joint Maxwell readout
-- statement:
--   Fix a family law, a signed root pair, and a mass index. The same finite survey supplies the signed mass and electric coupling for a spatially Wilson-gauged electron line. Take a fixed positive temporal step and finitely many nonzero photon momenta, with a sign specifying each incoming or outgoing energy, arbitrary complex spatial polarizations, and two external spinors. Assume each proper nonempty internal electron momentum is off shell. The joint external Maxwell law is strictly positive and normalized, and the fully contracted, amputated sourced inverse tends, as the nonzero spatial lattice parameter tends to zero, to the joint Maxwell readout with the measured photon factors divided out.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassPhotonJoint.lean#L59-L136

import Definitions.hex_75.hex_b1.Def_MarkovScatteringJoint_ParticleRootMassPhotonJoint

open scoped BigOperators Matrix Topology
open Filter MarkovScattering MarkovScattering.ParticleRootMass MarkovScattering.ParticleDiracLine
open MarkovScattering.ParticlePhoton (bitSign maxwellRho maxwellSpatial)
open MarkovScattering.ParticlePhoton.Limit (latticeMode amputate latticeSource finiteSpatialResponse_tendsto_orders)

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem MarkovScattering.ParticleRootMass.survey_spatialWilson_tendsto_maxwellJoint
    (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair) (i : Fin 3)
    (hg : 0 < g) (hp : 0 < gp) (hr : radius ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (p : Fin 3 → ℝ)
    (k : J → Fin 3 → ℝ) (hk : ∀ j, k j ≠ 0) (incoming : J → Bool)
    (ε : J → Fin 3 → ℂ) (u v : Spinor)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ →
      virtuality (sourceMomentum (latticeMode 0 t p)
        (fun j => latticeMode 0 (photonTransferEnergy (incoming j) (k j)) (k j)) S)
        (clock * gain L i : ℝ) ≠ 0) :
    let surveyReading := survey clock g gp radius L root
    let m := surveyReading.signedMass i
    let c := surveyReading.coupling
    let ω := fun j => photonTransferEnergy (incoming j) (k j)
    let E := fun S => t + ∑ j ∈ S, ω j
    let P := fun S d => p d + ∑ j ∈ S, k j d
    let D := fun a => amputate (fun S => freeKinetic (latticeMode a (E S) (P S)) (m : ℂ))
    let V := fun j => (c : ℂ) • slash (Fin.cases 0 (ε j))
    let ρ := fun j => maxwellRho δ (maxwellSpatial 0 (k j))
    ((∀ x : J → (J → Bool × Bool), 0 < externalLaw (resolvedBitLaw ρ) x) ∧
      (∑ x : J → (J → Bool × Bool), externalLaw (resolvedBitLaw ρ) x) = 1) ∧
    Tendsto (fun a => v ⬝ᵥ fun d =>
      ((sourcedKinetic (D a) (latticeSource a c P k ε))⁻¹ *ᵥ sourceBoundary u) (d,Finset.univ))
      (𝓝[≠] 0)
      (𝓝 (maxwellJointReading δ k (D 0) V u v)) := by sorry
