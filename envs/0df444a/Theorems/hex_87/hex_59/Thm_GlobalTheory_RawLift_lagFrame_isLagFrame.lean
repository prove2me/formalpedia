-- Prove2me | Theorems.hex_87.hex_59.Thm_GlobalTheory_RawLift_lagFrame_isLagFrame
-- name    : GlobalTheory.RawLift.lagFrame_isLagFrame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:03:21.709498+00:00
-- url     : https://prove2.me/theorems/8759a5b8-76f1-522c-b4dc-6d5604396035
-- title:
--   Raw Lift: lag Frame is Lag Frame
-- statement:
--   The Raw Lift construction uses the lag Frame is Lag Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagFrameIsLagFrame.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagFrameIsLagFrame.lean#L21-L31

import Mathlib
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagFrameIsLagFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RawLift
variable {D : D7}

theorem GlobalTheory.RawLift.lagFrame_isLagFrame (W : HSp D) (Y : Lag W) : IsLagFrame W Y (lagFrame W Y) := by sorry
