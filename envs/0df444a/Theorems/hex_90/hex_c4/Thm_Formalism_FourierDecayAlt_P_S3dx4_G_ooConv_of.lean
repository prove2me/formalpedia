-- Prove2me | Theorems.hex_90.hex_c4.Thm_Formalism_FourierDecayAlt_P_S3dx4_G_ooConv_of
-- name    : Formalism.FourierDecayAlt.P.S3dx4.G.ooConv_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:47:08.950995+00:00
-- url     : https://prove2.me/theorems/90c4b427-7461-43b3-afc6-539f1b232965
-- title:
--   G: oo Conv of
-- statement:
--   The G construction uses the oo Conv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/OOConv.lean#L17-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/OOConv.lean#L17-L171

import Definitions.hex_0d.hex_14.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingReduction
import Definitions.hex_3c.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OoConvOf
import Definitions.hex_20.hex_97.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_PhiReg
import Definitions.hex_28.hex_c0.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_OOConv
import Theorems.hex_b7.hex_e6.Thm_Formalism_FourierDecayAlt_P_S3dx4_ooConv_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
open Formalism.FourierDecayAlt.P.S3dx4.G
set_option maxHeartbeats 1000000

theorem Formalism.FourierDecayAlt.P.S3dx4.G.ooConv_of (hSch : SchurH) (hNIs : CompanionTheory.D.Upq.BesselFunctionalConstruction.NormIdSm) (hNI : NormInv) (hGG : GrowthG) (hDD : CompanionTheory.D.Upq.BesselFunctionalConstruction.DecDD)
    (hBC : CompanionTheory.D.Upq.BesselFunctionalConstruction.BeConv) : CompanionTheory.D.Upq.BesselFunctionalConstruction.OOConv := by sorry
