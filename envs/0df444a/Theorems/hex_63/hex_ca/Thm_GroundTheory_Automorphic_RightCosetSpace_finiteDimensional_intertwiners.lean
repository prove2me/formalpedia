-- Prove2me | Theorems.hex_63.hex_ca.Thm_GroundTheory_Automorphic_RightCosetSpace_finiteDimensional_intertwiners
-- name    : GroundTheory.Automorphic.RightCosetSpace.finiteDimensional_intertwiners
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:45.525444+00:00
-- url     : https://prove2.me/theorems/63cab8f7-7ff8-5994-a1d1-22d57208476c
-- title:
--   Right Coset Space: finite Dimensional intertwiners
-- statement:
--   The Right Coset Space construction uses the finite Dimensional intertwiners property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DiscreteDecomposition.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DiscreteDecomposition.lean#L35-L38

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_7e.hex_d8.Def_GroundTheory_AutomorphicForms_DiscreteDecomposition
import Theorems.hex_f7.hex_29.Thm_GroundTheory_Automorphic_UnitaryRep_finiteDimensional_intertwiners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.finiteDimensional_intertwiners {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {σ : UnitaryRep G K} (hσ : σ.IsIrreducible) :
    FiniteDimensional ℂ (σ.intertwiners (rightRegularRep Γ μ)) := by sorry
