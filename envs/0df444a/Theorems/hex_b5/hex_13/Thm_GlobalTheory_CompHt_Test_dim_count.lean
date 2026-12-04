-- Prove2me | Theorems.hex_b5.hex_13.Thm_GlobalTheory_CompHt_Test_dim_count
-- name    : GlobalTheory.CompHt.Test.dim_count
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:25.555008+00:00
-- url     : https://prove2.me/theorems/b51307df-df69-532c-ba05-8a86b5b67e70
-- title:
--   Test: dim count
-- statement:
--   The Test construction uses the dim count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L71-L74

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal

theorem GlobalTheory.CompHt.Test.dim_count (p q : ℕ) : p * q + p * (p - 1) / 2 + q * (q - 1) / 2 = (p + q) * (p + q - 1) / 2 := by sorry
