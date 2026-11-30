-- Prove2me | Theorems.hex_8f.hex_35.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_conjOrbitFun_eq_smul
-- name    : GroundTheory.Automorphic.RightCosetSpace.integral_conjOrbitFun_eq_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:23.911971+00:00
-- url     : https://prove2.me/theorems/8f35d9e7-93c9-571c-b583-09661c2d4c61
-- title:
--   Right Coset Space: integral conj Orbit Fun eq smul
-- statement:
--   The Right Coset Space construction uses the integral conj Orbit Fun eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L220-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L220-L235

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G)

theorem GroundTheory.Automorphic.RightCosetSpace.integral_conjOrbitFun_eq_smul [μ.IsMulLeftInvariant] (γ : G)
    (ν : Measure (Subgroup.centralizer {γ})) [ν.IsMulLeftInvariant]
    {ρ : Measure (RightCosetSpace (Subgroup.centralizer {γ}))}
    (hρ : IsWeilMeasure (Subgroup.centralizer {γ}) μ ν ρ)
    (f : CompactlySupportedContinuousMap G ℂ) :
    ∫ x, conjOrbitFun (centralizerIn Γ γ) (centralizerIn_le_centralizer Γ γ) f x
        ∂quotientMeasure (centralizerIn Γ γ) μ =
      (quotientMeasure (centralizerLattice Γ γ) ν univ).toReal •
        ∫ y, conjOrbitFun (Subgroup.centralizer {γ}) le_rfl f y ∂ρ := by sorry
