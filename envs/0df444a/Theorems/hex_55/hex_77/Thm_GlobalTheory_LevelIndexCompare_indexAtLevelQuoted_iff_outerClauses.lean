-- Prove2me | Theorems.hex_55.hex_77.Thm_GlobalTheory_LevelIndexCompare_indexAtLevelQuoted_iff_outerClauses
-- name    : GlobalTheory.LevelIndexCompare.indexAtLevelQuoted_iff_outerClauses
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:38.910318+00:00
-- url     : https://prove2.me/theorems/55775597-afd2-544b-a33f-1a39a32a85aa
-- title:
--   Level Index Compare: index At Level Quoted iff outer Clauses
-- statement:
--   The Level Index Compare construction uses the index At Level Quoted iff outer Clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L422-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L422-L424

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

theorem GlobalTheory.LevelIndexCompare.indexAtLevelQuoted_iff_outerClauses (h : ∀ τ ∈ topsOf D.host D.eTau, (D.fm u).aTop τ = product_first_zeroth_parts.amax D u) :
    IndexAtLevelKnown D u ↔ OuterClauses D u := by sorry
