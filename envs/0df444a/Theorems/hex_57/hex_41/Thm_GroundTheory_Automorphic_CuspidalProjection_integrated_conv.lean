-- Prove2me | Theorems.hex_57.hex_41.Thm_GroundTheory_Automorphic_CuspidalProjection_integrated_conv
-- name    : GroundTheory.Automorphic.CuspidalProjection.integrated_conv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:21:58.375434+00:00
-- url     : https://prove2.me/theorems/574170c5-8381-5ea8-9a56-2d0583ba58fb
-- title:
--   Cuspidal Projection: integrated conv
-- statement:
--   The Cuspidal Projection construction uses the integrated conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L33-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L33-L78

import Mathlib
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
import Theorems.hex_02.hex_cf.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_conv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H)

theorem GroundTheory.Automorphic.CuspidalProjection.integrated_conv (f₁ f₂ : CompactlySupportedContinuousMap G ℂ) :
    π.integrated μ (UnitaryRep.ccToL1 μ (conv μ f₁ f₂)) =
      π.integrated μ (UnitaryRep.ccToL1 μ f₁) ∘L π.integrated μ (UnitaryRep.ccToL1 μ f₂) := by sorry
