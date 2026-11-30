-- Prove2me | Theorems.hex_58.hex_47.Thm_Formalism_MainNotions_ColumnSystems_Pf_filter_len_iff
-- name    : Formalism.MainNotions.ColumnSystems.Pf.filter_len_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:22.912125+00:00
-- url     : https://prove2.me/theorems/5847f253-934a-57cb-a18d-acfbcd5987d4
-- title:
--   Pf: filter len iff
-- statement:
--   The Pf construction uses the filter len iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L139-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L139-L165

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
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
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.filter_len_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (hP : ∀ i i' : Fin n, i ≤ i' → P i' → P i)
    (i : Fin n) : (i : ℕ) < ((List.finRange n).filter (fun i => decide (P i))).length ↔ P i := by sorry
