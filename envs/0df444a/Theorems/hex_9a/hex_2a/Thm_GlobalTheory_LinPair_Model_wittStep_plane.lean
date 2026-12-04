-- Prove2me | Theorems.hex_9a.hex_2a.Thm_GlobalTheory_LinPair_Model_wittStep_plane
-- name    : GlobalTheory.LinPair.Model.wittStep_plane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:40.537366+00:00
-- url     : https://prove2.me/theorems/9a2aece2-3287-5f14-838e-83a2f8a91f27
-- title:
--   Model: witt Step plane
-- statement:
--   The Model construction uses the witt Step plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L134-L138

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
variable {k E : Type} [Field k] [Field E] [Algebra k E] (c : E →ₐ[k] E)

theorem GlobalTheory.LinPair.Model.wittStep_plane : IsWittStep c 1 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) E) (1 : Matrix (Fin 0) (Fin 0) E) := by sorry
