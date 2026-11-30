-- Prove2me | Theorems.hex_8a.hex_14.Thm_GlobalTheory_OrbitBoundStdRec_orbit_bound_rec
-- name    : GlobalTheory.OrbitBoundStdRec.orbit_bound_rec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:09:31.136968+00:00
-- url     : https://prove2.me/theorems/8a147017-53b1-593c-ab3e-af8b84bda598
-- title:
--   Orbit Bound Std Rec: orbit bound rec
-- statement:
--   The Orbit Bound Std Rec construction uses the orbit bound rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrbitBoundStandardSeriesInertPlaces.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrbitBoundStandardSeriesInertPlaces.lean#L22-L42

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Definitions.hex_08.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZeroStatement
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperatorStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundStandardSeriesInertPlaces
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.OrbitBoundStdRec

theorem GlobalTheory.OrbitBoundStdRec.orbit_bound_rec : ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Ee : OrbitPlaces.Ent D), OrbitPlaces.Shape D L X Ee →
    (∀ u, ∀ i < D.R.m, ∀ t ∈ D.host.TT, Ee.row u i (false, t) 0 - Ee.row u i (false, t) 1 ≤ 2 * L.sc.a) → 5 ≤ K.dl1 → 4 ≤ K.dl2 →
    BeFam D Ee.ep Ee.be → (Ee.sg = fun _ _ => -1) → OrbitPlaces.OrbitBoundWithoutOperator Ee X K := by sorry
