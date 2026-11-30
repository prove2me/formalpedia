-- Prove2me | Theorems.hex_72.hex_aa.Thm_GlobalTheory_IndexVolume_index_mul_card_bar
-- name    : GlobalTheory.IndexVolume.index_mul_card_bar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:36.969803+00:00
-- url     : https://prove2.me/theorems/72aa6482-04cc-551b-b9e1-e14082adfbd6
-- title:
--   Index Volume: index mul card bar
-- statement:
--   The Index Volume construction uses the index mul card bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L64-L78

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.IndexVolume.index_mul_card_bar {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup (GL n O)}
    (hH : princ O n ≤ H) :
    H.index * Nat.card (bar H) = Nat.card (GL n (IsLocalRing.ResidueField O)) := by sorry
