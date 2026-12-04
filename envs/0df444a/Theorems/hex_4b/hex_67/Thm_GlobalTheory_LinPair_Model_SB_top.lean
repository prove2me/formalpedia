-- Prove2me | Theorems.hex_4b.hex_67.Thm_GlobalTheory_LinPair_Model_SB_top
-- name    : GlobalTheory.LinPair.Model.SB_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:21:53.439238+00:00
-- url     : https://prove2.me/theorems/4b67f973-9a13-571e-bfe9-90f3cc3c8f93
-- title:
--   Model: SB top
-- statement:
--   The Model construction uses the SB top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L73-L74

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model

theorem GlobalTheory.LinPair.Model.SB_top (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] : SB Y = ⊤ := by sorry
