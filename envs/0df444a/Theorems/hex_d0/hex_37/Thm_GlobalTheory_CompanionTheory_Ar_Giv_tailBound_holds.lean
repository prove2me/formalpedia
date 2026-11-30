-- Prove2me | Theorems.hex_d0.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailBound_holds
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.tailBound_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:46.304746+00:00
-- url     : https://prove2.me/theorems/d0372b6b-5de7-50ac-bd5c-87d21a6ee6aa
-- title:
--   Giv: tail Bound holds
-- statement:
--   The Giv construction uses the tail Bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailBoundStatementHolds.lean#L237-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailBoundStatementHolds.lean#L237-L377

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open ReciprocityTheory.AnForm.P.TailBoundAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.tailBound_holds : TailBoundStatement := by sorry
