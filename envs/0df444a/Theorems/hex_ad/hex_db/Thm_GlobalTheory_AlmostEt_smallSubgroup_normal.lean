-- Prove2me | Theorems.hex_ad.hex_db.Thm_GlobalTheory_AlmostEt_smallSubgroup_normal
-- name    : GlobalTheory.AlmostEt.smallSubgroup_normal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:13:44.928689+00:00
-- url     : https://prove2.me/theorems/addb944a-c9be-524a-975b-eea22f1685d6
-- title:
--   Almost Et: small Subgroup normal
-- statement:
--   The Almost Et construction uses the small Subgroup normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBound.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBound.lean#L49-L62

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]

theorem GlobalTheory.AlmostEt.smallSubgroup_normal (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x) :
    (smallSubgroup v hv).Normal := by sorry
