-- Prove2me | Theorems.hex_84.hex_db.Thm_GlobalTheory_ThetaFiresProbe_one_le_aPl_last
-- name    : GlobalTheory.ThetaFiresProbe.one_le_aPl_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:42:44.269284+00:00
-- url     : https://prove2.me/theorems/84dbe55c-f766-52aa-b5e2-da75d0d8e455
-- title:
--   Theta Fires Probe: one le a Pl last
-- statement:
--   The Theta Fires Probe construction uses the one le a Pl last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/OneLeAPlLast.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/OneLeAPlLast.lean#L41-L53

import Mathlib
import Definitions.hex_fc.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ThetaKernelFiring
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.ThetaFiresProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.ThetaFiresProbe.one_le_aPl_last (i : Fin D.R.m) (τ : D.what₂.Tau) :
    1 ≤ aPl D i (D.R.k + i) τ (D.R.k + i - 1) := by sorry
