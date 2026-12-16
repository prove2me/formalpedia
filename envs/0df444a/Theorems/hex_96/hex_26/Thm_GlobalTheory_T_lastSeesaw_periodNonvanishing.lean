-- Prove2me | Theorems.hex_96.hex_26.Thm_GlobalTheory_T_lastSeesaw_periodNonvanishing
-- name    : GlobalTheory.T.lastSeesaw_periodNonvanishing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:22:55.51494+00:00
-- url     : https://prove2.me/theorems/96264841-8859-533b-995e-b85c0c1128aa
-- title:
--   T: last Seesaw period Nonvanishing
-- statement:
--   The T construction uses the last Seesaw period Nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastSeesawPeriodNonvanishingStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastSeesawPeriodNonvanishingStatement.lean#L11-L12

import Mathlib
import Definitions.hex_16.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawPeriodNonvanishing
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ce.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawPeriodNonvanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lastSeesaw_periodNonvanishing : ∀ D : D7, UpLast D := by sorry
