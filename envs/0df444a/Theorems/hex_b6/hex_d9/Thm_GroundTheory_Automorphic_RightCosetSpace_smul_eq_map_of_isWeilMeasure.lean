-- Prove2me | Theorems.hex_b6.hex_d9.Thm_GroundTheory_Automorphic_RightCosetSpace_smul_eq_map_of_isWeilMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.smul_eq_map_of_isWeilMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:18:57.428754+00:00
-- url     : https://prove2.me/theorems/b6d9ac23-76e8-5398-b505-2eeaf9bedb8d
-- title:
--   Right Coset Space: smul eq map of is Weil Measure
-- statement:
--   The Right Coset Space construction uses the smul eq map of is Weil Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L178-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L178-L218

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

theorem GroundTheory.Automorphic.RightCosetSpace.smul_eq_map_of_isWeilMeasure [μ.IsMulLeftInvariant] (γ : G)
    (ν : Measure (Subgroup.centralizer {γ})) [ν.IsMulLeftInvariant]
    {ρ : Measure (RightCosetSpace (Subgroup.centralizer {γ}))}
    (hρ : IsWeilMeasure (Subgroup.centralizer {γ}) μ ν ρ) :
    quotientMeasure (centralizerLattice Γ γ) ν univ • ρ =
      Measure.map (mapOfLe (centralizerIn_le_centralizer Γ γ))
        (quotientMeasure (centralizerIn Γ γ) μ) := by sorry
