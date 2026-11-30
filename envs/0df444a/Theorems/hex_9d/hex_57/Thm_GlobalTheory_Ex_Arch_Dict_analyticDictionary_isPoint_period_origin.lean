-- Prove2me | Theorems.hex_9d.hex_57.Thm_GlobalTheory_Ex_Arch_Dict_analyticDictionary_isPoint_period_origin
-- name    : GlobalTheory.Ex.Arch.Dict.analyticDictionary_isPoint_period_origin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:25.165205+00:00
-- url     : https://prove2.me/theorems/9d578217-adde-5e82-a1d8-b3903e8edecc
-- title:
--   Dict: analytic Dictionary is Point period origin
-- statement:
--   The Dict construction uses the analytic Dictionary is Point period origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AnalyticDictionaryIsPointPeriodOrigin.lean#L146-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AnalyticDictionaryIsPointPeriodOrigin.lean#L146-L182

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O} (d : Dict N B)

theorem GlobalTheory.Ex.Arch.Dict.analyticDictionary_isPoint_period_origin (la : B.La) : d.IsPt (B.P0 la) (N.io (d.eX la.y)) := by sorry
