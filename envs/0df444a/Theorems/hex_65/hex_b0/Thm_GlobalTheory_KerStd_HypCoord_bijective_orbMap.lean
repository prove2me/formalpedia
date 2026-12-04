-- Prove2me | Theorems.hex_65.hex_b0.Thm_GlobalTheory_KerStd_HypCoord_bijective_orbMap
-- name    : GlobalTheory.KerStd.HypCoord.bijective_orbMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:55.047226+00:00
-- url     : https://prove2.me/theorems/65b05b76-63c0-5da2-a881-68da023832c8
-- title:
--   Hyp Coord: bijective orb Map
-- statement:
--   The Hyp Coord construction uses the bijective orb Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearFormsHyperbolicCoordinatesEqTarget.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearFormsHyperbolicCoordinatesEqTarget.lean#L75-L93

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearFormsHyperbolicCoordinatesEqTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord

theorem GlobalTheory.KerStd.HypCoord.bijective_orbMap (D : D7) (p : ℕ) (R : Finset (OrbitPlaces.Pl D)) (hR : OrbitPlaces.IsReps D p R) :
    Function.Bijective (fun y : R × ZMod (nP D p) => OrbitPlaces.orbMap D p y.1 y.2) := by sorry
