-- Prove2me | Theorems.hex_c2.hex_97.Thm_GlobalTheory_LiftSizeCompare_telescope
-- name    : GlobalTheory.LiftSizeCompare.telescope
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:32.657443+00:00
-- url     : https://prove2.me/theorems/c297be11-d3ec-50b5-9930-86f7b4f64c63
-- title:
--   Lift Size Compare: telescope
-- statement:
--   The Lift Size Compare construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HookREqHookProd.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HookREqHookProd.lean#L14-L24

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ThetaLift
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HookREqHookProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.LiftSizeCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SchurTensorLattices

theorem GlobalTheory.LiftSizeCompare.telescope (a k b : ℕ) (hb : b ≤ a) :
    (∏ c ∈ Finset.range b, (a - c - 1 + (k + 1) + 1)) * (a - b + k + 1) =
      (∏ c ∈ Finset.range b, (a - c - 1 + k + 1)) * (a + k + 1) := by sorry
