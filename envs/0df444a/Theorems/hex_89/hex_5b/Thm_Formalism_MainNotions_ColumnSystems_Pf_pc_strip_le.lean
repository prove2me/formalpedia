-- Prove2me | Theorems.hex_89.hex_5b.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_strip_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pc_strip_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:30.031438+00:00
-- url     : https://prove2.me/theorems/895b59ed-7da4-5a06-b5f9-d476c640b805
-- title:
--   Pf: pc strip le
-- statement:
--   The Pf construction uses the pc strip le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L11-L17

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.pc_strip_le {r : ℕ} {nu mu : Fin r → ℤ} {g : ℕ} (h : Strip nu mu g) (i : Fin r) : nu i ≤ mu i + g := by sorry
