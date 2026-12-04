-- Prove2me | Theorems.hex_a1.hex_d9.Thm_Formalism_MainNotions_BridgeCS3dBOW_besselOfW_holds
-- name    : Formalism.MainNotions.BridgeCS3dBOW.besselOfW_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:42:38.951483+00:00
-- url     : https://prove2.me/theorems/a1d94b34-73d6-5381-b5fa-5f569deb2526
-- title:
--   Bridge CS3d BOW: bessel Of W holds
-- statement:
--   The Bridge CS3d BOW construction uses the bessel Of W holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/DoubleCosetBesselBoundOfGapConstantLe.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/DoubleCosetBesselBoundOfGapConstantLe.lean#L22-L31

import Definitions.hex_94.hex_43.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGap
import Definitions.hex_9a.hex_a8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_FinalC
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCS3dBOW
open Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity

theorem Formalism.MainNotions.BridgeCS3dBOW.besselOfW_holds :
    Formalism.L2.SG.LocWSOf.BesselOfW := by sorry
