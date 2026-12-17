-- Prove2me | Theorems.hex_b3.hex_5b.Thm_PositivityTheory_ResPlug_GBnd_linearIndependent_toCotangent_of_span
-- name    : PositivityTheory.ResPlug.GBnd.linearIndependent_toCotangent_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:22:25.368079+00:00
-- url     : https://prove2.me/theorems/b35ba119-34b0-52e5-9180-9dac707e2136
-- title:
--   GBnd: linear Independent to Cotangent of span
-- statement:
--   The GBnd construction uses the linear Independent to Cotangent of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/RqGbnd.lean#L94-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/RqGbnd.lean#L94-L148

import Mathlib
import Definitions.hex_b1.hex_96.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroBotOfEff
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_2b.hex_33.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IrreducibleComponentsOfSupport
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_ec.hex_a7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_GermRegularParameters
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_f6.hex_5f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorRadical
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Definitions.hex_a6.hex_2a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsEraseMember
import Definitions.hex_34.hex_96.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealGeometry
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AdaptedParameters
import Definitions.hex_14.hex_fc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_LocalParameters
import Definitions.hex_63.hex_d8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_LocalNormalForm
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_13.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_RqGbnd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.GBnd
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open scoped TensorProduct

theorem PositivityTheory.ResPlug.GBnd.linearIndependent_toCotangent_of_span {A : Type*} [CommRing A] [IsLocalRing A] [IsRegularLocalRing A]
    (d : ℕ) (y : Fin d → A) (hy : ∀ i, y i ∈ IsLocalRing.maximalIdeal A)
    (hspan : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A)
    (hdim : (d : WithBot ℕ∞) = ringKrullDim A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun i => (IsLocalRing.maximalIdeal A).toCotangent ⟨y i, hy i⟩ :
        Fin d → IsLocalRing.CotangentSpace A) := by sorry
