-- Prove2me | Theorems.hex_5b.hex_d6.Thm_GlobalTheory_InertLatIndex_finMat_apply
-- name    : GlobalTheory.InertLatIndex.finMat_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:20.909924+00:00
-- url     : https://prove2.me/theorems/5bd6b1c0-5e10-586d-a8f7-f430f486a13f
-- title:
--   Inert Lat Index: fin Mat apply
-- statement:
--   The Inert Lat Index construction uses the fin Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeIndexEqLocalUnitaryIndexAtInert.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeIndexEqLocalUnitaryIndexAtInert.lean#L56-L57

import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexTransferAlongProjection
import Definitions.hex_0b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeIndexEqLocalUnitaryIndexAtInert
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.InertLatIndex
open GlobalTheory.InertLoc Formalism.UG

theorem GlobalTheory.InertLatIndex.finMat_apply {D : D7} {W : HSp D} (x : GA D W) (i j : Fin W.rank) :
    finMat D.sp.cm.sig W.gram x i j = finPart D (Formalism.L2.Theta.mt W x i j) := by sorry
