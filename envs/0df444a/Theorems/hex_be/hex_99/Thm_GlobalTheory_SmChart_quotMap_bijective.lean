-- Prove2me | Theorems.hex_be.hex_99.Thm_GlobalTheory_SmChart_quotMap_bijective
-- name    : GlobalTheory.SmChart.quotMap_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:08.966528+00:00
-- url     : https://prove2.me/theorems/be992133-fa0c-5cc7-a99a-632abd1290e7
-- title:
--   Sm Chart: quot Map bijective
-- statement:
--   The Sm Chart construction uses the quot Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictlySemistableChartAtOfSmooth.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictlySemistableChartAtOfSmooth.lean#L67-L69

import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsStrictlySemistableIff
import Definitions.hex_c4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.SmChart
open MvPolynomial

theorem GlobalTheory.SmChart.quotMap_bijective {O : Type} [CommRing O] (ϖ : O) (n : ℕ) : Function.Bijective (quotMap ϖ n) := by sorry
