-- Prove2me | Theorems.hex_55.hex_74.Thm_GlobalTheory_LiftSizeCompare_row_hook
-- name    : GlobalTheory.LiftSizeCompare.row_hook
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:31.169277+00:00
-- url     : https://prove2.me/theorems/55746094-b01d-5aee-be75-4726f4a06536
-- title:
--   Lift Size Compare: row hook
-- statement:
--   The Lift Size Compare construction uses the row hook property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HookREqHookProd.lean#L26-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HookREqHookProd.lean#L26-L91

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

theorem GlobalTheory.LiftSizeCompare.row_hook (ν : ℕ → ℕ) (r k : ℕ) (hν : ∀ x y, x ≤ y → y < r + 1 + k → ν y ≤ ν x) :
    (∏ c ∈ Finset.range (ν r),
        ((ν r - c - 1) + ((Finset.Ioo r (r + 1 + k)).filter (fun r' => c < ν r')).card + 1)) *
      ∏ l ∈ Finset.Ioo r (r + 1 + k), (ν r - ν l + (l - r)) = (ν r + k).factorial := by sorry
