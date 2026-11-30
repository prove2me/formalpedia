-- Prove2me | Theorems.hex_a9.hex_07.Thm_GlobalTheory_LevelIndexCompare_boundMax_sub_boundQuoted
-- name    : GlobalTheory.LevelIndexCompare.boundMax_sub_boundQuoted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:52:39.189811+00:00
-- url     : https://prove2.me/theorems/a907542e-6f27-5bbe-aa4d-4d07a0360cbe
-- title:
--   Level Index Compare: bound Max sub bound Quoted
-- statement:
--   The Level Index Compare construction uses the bound Max sub bound Quoted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L365-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L365-L371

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

theorem GlobalTheory.LevelIndexCompare.boundMax_sub_boundQuoted (w : D.what₂.places.Pl) :
    boundMax_vp D u w - boundQuoted_vp D u w = (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w,
      ((product_first_zeroth_parts.amax D u : ℝ) - ((D.fm u).aTop ((D.fm u).tauOf w v) : ℝ)) / D.R.k := by sorry
