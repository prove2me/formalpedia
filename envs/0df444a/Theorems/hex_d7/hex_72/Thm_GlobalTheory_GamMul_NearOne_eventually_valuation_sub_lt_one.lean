-- Prove2me | Theorems.hex_d7.hex_72.Thm_GlobalTheory_GamMul_NearOne_eventually_valuation_sub_lt_one
-- name    : GlobalTheory.GamMul.NearOne.eventually_valuation_sub_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:06.843966+00:00
-- url     : https://prove2.me/theorems/d772fcb9-f881-5a3b-9423-31aed51568e3
-- title:
--   Near One: eventually valuation sub lt one
-- statement:
--   The Near One construction uses the eventually valuation sub lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxSubsetOfMemNhdsZero.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxSubsetOfMemNhdsZero.lean#L10-L16

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_04.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxSubsetOfMemNhdsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.NearOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GamMul.NearOne.eventually_valuation_sub_lt_one (a : k) : ∀ᶠ x in nhds a, valuation k (x - a) < 1 := by sorry
