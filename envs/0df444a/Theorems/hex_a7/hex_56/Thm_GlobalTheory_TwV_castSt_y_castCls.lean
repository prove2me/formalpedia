-- Prove2me | Theorems.hex_a7.hex_56.Thm_GlobalTheory_TwV_castSt_y_castCls
-- name    : GlobalTheory.TwV.castSt_y_castCls
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:26:05.639172+00:00
-- url     : https://prove2.me/theorems/a756e45f-86ee-546a-aaa3-265adabed54e
-- title:
--   Tw V: cast St y cast Cls
-- statement:
--   The Tw V construction uses the cast St y cast Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepTwistAtClassRepEqCharPowDet.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepTwistAtClassRepEqCharPowDet.lean#L12-L14

import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_ff.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepTwistAtClassRepEqCharPowDet
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.castSt_y_castCls {D : D7} {u : D.what₂.Word} {C C' : ColumnChain D.R D.what₂.Tau (D.hcW u)} (h : C = C') {i : ℕ} {hi : i ≤ D.R.m}
    (S : GlobalTheory.TwU.StepCharts C i hi) (c : C.cls i) : (castSt h S).y (castCls h i c) = S.y c := by sorry
