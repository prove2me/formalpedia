-- Prove2me | Theorems.hex_ac.hex_bc.Thm_P2M_GlobalTheory_TwV_DelB_map_linSub__30476998eb40
-- name    : P2M_GlobalTheory_TwV_DelB_map_linSub__30476998eb40
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:02:05.941586+00:00
-- url     : https://prove2.me/theorems/acbc33cb-d2eb-5f45-a545-cf01a68e2994
-- title:
--   P2 M Global Theory Tw V Del B map lin Sub  30476998eb40: P2 M Global Theory Tw V Del B map lin Sub  30476998eb40
-- statement:
--   The P2 M Global Theory Tw V Del B map lin Sub  30476998eb40 construction uses the P2 M Global Theory Tw V Del B map lin Sub  30476998eb40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaSeriesPairOfPullbackKernelFunction.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaSeriesPairOfPullbackKernelFunction.lean#L16-L20

import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_ad.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TaylorDirLinear
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Definitions.hex_14.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TaylorSeriesMatrixPullbackEqLinearSubstitutionStatement
import Definitions.hex_b6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DifferentiableOfUnitaryMatrixPullbackDifferentiaStatement
import Definitions.hex_b6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicSeriesAlgebraicMultipleViaPlaceExtensionStatement
import Definitions.hex_97.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullbackThenFrameSubstitutionEqChangedFramesStatement
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesPairOfPullbackKernelFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB

theorem P2M_GlobalTheory_TwV_DelB_map_linSub__30476998eb40 {σ R S : Type} [Fintype σ] [CommRing R] [CommRing S] (h : R →+* S) (B : σ → σ → R)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.map h (linSub B f) = linSub (fun x y => h (B x y)) (MvPowerSeries.map h f) := by sorry

alias «GlobalTheory».«TwV».«DelB».«map_linSub'» := P2M_GlobalTheory_TwV_DelB_map_linSub__30476998eb40
