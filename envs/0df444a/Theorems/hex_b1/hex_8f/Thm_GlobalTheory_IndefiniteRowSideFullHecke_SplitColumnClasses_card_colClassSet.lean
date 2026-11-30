-- Prove2me | Theorems.hex_b1.hex_8f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitColumnClasses_card_colClassSet
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.card_colClassSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:08:11.584949+00:00
-- url     : https://prove2.me/theorems/b18fbe68-d790-5aff-be76-c1976a559504
-- title:
--   Split Column Classes: card col Class Set
-- statement:
--   The Split Column Classes construction uses the card col Class Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SplitColumnClasses.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SplitColumnClasses.lean#L25-L28

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.card_colClassSet (D : D7) (L : LevelData D) (u : D.what₂.Word) :
    Nat.card (ColClassSet D L u) = Nat.card ((D.mem u).C.cls 0) := by sorry
