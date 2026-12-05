-- Prove2me | Theorems.hex_71.hex_61.Thm_GlobalTheory_LevelIndexCompare_compare
-- name    : GlobalTheory.LevelIndexCompare.compare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:03.014136+00:00
-- url     : https://prove2.me/theorems/7161fbcb-3e5d-538d-94bc-54e2689cbe7c
-- title:
--   Level Index Compare: compare
-- statement:
--   The Level Index Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L454-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L454-L471

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.LevelIndexCompare.compare :
    (∀ C, product_first_zeroth_parts.Conclusion5 D u C ↔ IndexWith D u (boundMax_vp D u) ∧ MiddleClause D u C) ∧
    (OuterClauses D u ↔ IndexWith D u (boundMax_vp D u)) ∧
    (IndexAtLevelKnown D u ↔ IndexWith D u (boundQuoted_vp D u)) ∧
    (IndexAtLevel D u ↔ TopsStable D u ∧ IndexWith D u (boundFine_vp D u)) ∧
    (product_first_zeroth_parts.Conclusion1 D u → TopsStable D u) ∧
    (∀ w, boundFine_vp D u w ≤ boundCoarse_vp D u w ∧
      (product_first_zeroth_parts.HidaSetting D u → boundCoarse_vp D u w ≤ boundQuoted_vp D u w) ∧
      boundQuoted_vp D u w ≤ boundMax_vp D u w ∧ boundMax_vp D u w ≤ boundPrice_vp D u w) ∧
    (product_first_zeroth_parts.HidaSetting D u → IndexAtLevel D u → OuterClauses D u) ∧
    (IndexAtLevelKnown D u → OuterClauses D u) ∧
    ((∀ τ ∈ topsOf D.host D.eTau, (D.fm u).aTop τ = product_first_zeroth_parts.amax D u) →
      (IndexAtLevelKnown D u ↔ OuterClauses D u)) := by sorry
