-- Prove2me | Theorems.hex_96.hex_8b.Thm_GlobalTheory_KFiniteDetermined_restrInj
-- name    : GlobalTheory.KFiniteDetermined.restrInj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:51.339591+00:00
-- url     : https://prove2.me/theorems/968bf330-f93d-556b-80f3-4e2261a18d4d
-- title:
--   KFinite Determined: restr Inj
-- statement:
--   The KFinite Determined construction uses the restr Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemKFinOfMemLowT.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemKFinOfMemLowT.lean#L16-L19

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
  MeasureTheory NumberField Matrix
open GlobalTheory GlobalTheory.KFiniteDetermined
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.KFiniteDetermined.restrInj : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.RestrInj D := by sorry
