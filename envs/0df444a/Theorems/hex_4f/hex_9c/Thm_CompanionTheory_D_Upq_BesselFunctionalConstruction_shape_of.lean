-- Prove2me | Theorems.hex_4f.hex_9c.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_shape_of
-- name    : CompanionTheory.D.Upq.BesselFunctionalConstruction.shape_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T16:46:51.68281+00:00
-- url     : https://prove2.me/theorems/4f9c413d-42a4-5cf8-8cd1-b990236be02a
-- title:
--   Bessel Functional Construction: shape of
-- statement:
--   The Bessel Functional Construction construction uses the shape of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/KFinFormOf.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/KFinFormOf.lean#L27-L43

import Definitions.hex_0d.hex_14.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingReduction
import Definitions.hex_09.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2NormScaling
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_71.hex_56.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_KFinFormOf
import Theorems.hex_93.hex_d5.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_shape_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.BesselFunctionalConstruction
open Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DDSmoothness

theorem CompanionTheory.D.Upq.BesselFunctionalConstruction.shape_of (hR : RankOne) (hBB : BeBessel) : Shape := by sorry
