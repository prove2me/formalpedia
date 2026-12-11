-- Prove2me | Theorems.hex_a0.hex_6e.Thm_GlobalTheory_CoefDuty_OPinModel_labFixed_of_typesTrue
-- name    : GlobalTheory.CoefDuty.OPinModel.labFixed_of_typesTrue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:40:58.033569+00:00
-- url     : https://prove2.me/theorems/a06e513e-e298-5680-a551-8cd082a9f606
-- title:
--   OPin Model: lab Fixed of types True
-- statement:
--   The OPin Model construction uses the lab Fixed of types True property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabFixedOfTypesTrue.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabFixedOfTypesTrue.lean#L20-L21

import Mathlib
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.OPinModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.Mem.Col2

theorem GlobalTheory.CoefDuty.OPinModel.labFixed_of_typesTrue {D : D7} {P : PiBar D.host} {W : Omg D.host} (h : TypesTrue D.ntypes P W) : LabFixed D := by sorry
