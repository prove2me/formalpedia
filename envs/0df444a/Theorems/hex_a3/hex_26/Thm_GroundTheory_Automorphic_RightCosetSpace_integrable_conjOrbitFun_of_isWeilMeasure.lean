-- Prove2me | Theorems.hex_a3.hex_26.Thm_GroundTheory_Automorphic_RightCosetSpace_integrable_conjOrbitFun_of_isWeilMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.integrable_conjOrbitFun_of_isWeilMeasure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:17.759861+00:00
-- url     : https://prove2.me/theorems/a3267054-c24d-5a9d-bef3-2e9be96bdfc2
-- title:
--   Right Coset Space: integrable conj Orbit Fun of is Weil Measure
-- statement:
--   The Right Coset Space construction uses the integrable conj Orbit Fun of is Weil Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCompact.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCompact.lean#L90-L110

import Mathlib
import Definitions.hex_7e.hex_d8.Def_GroundTheory_AutomorphicForms_DiscreteDecomposition
import Definitions.hex_bd.hex_3f.Def_GroundTheory_AutomorphicForms_TraceFormulaSpectral
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_TraceFormulaMultiplicity
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
omit [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.integrable_conjOrbitFun_of_isWeilMeasure (f : CompactlySupportedContinuousMap G ℂ)
    (γ : Γ) (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure]
    {ρ : Measure (RightCosetSpace (Subgroup.centralizer {(γ : G)}))}
    (hρ : IsWeilMeasure (Subgroup.centralizer {(γ : G)}) μ ν ρ) :
    Integrable (conjOrbitFun (Subgroup.centralizer {(γ : G)}) le_rfl f) ρ := by sorry
