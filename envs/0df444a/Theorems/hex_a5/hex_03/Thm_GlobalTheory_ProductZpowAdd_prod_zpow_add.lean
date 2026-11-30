-- Prove2me | Theorems.hex_a5.hex_03.Thm_GlobalTheory_ProductZpowAdd_prod_zpow_add
-- name    : GlobalTheory.ProductZpowAdd.prod_zpow_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:09.257594+00:00
-- url     : https://prove2.me/theorems/a5032e57-f486-5ac6-92b2-6af0227d4776
-- title:
--   Product Zpow Add: prod zpow add
-- statement:
--   The Product Zpow Add construction uses the prod zpow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdZpowAdd.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdZpowAdd.lean#L5-L10

import Mathlib
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdZpowAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProductZpowAdd

theorem GlobalTheory.ProductZpowAdd.prod_zpow_add {F : Type} [inst : Field F] {d : ℕ} (x : Fin (d + 1) → F)
    (hx : ∀ i : Fin (d + 1), x i ≠ 0) (m n : Fin (d + 1) → ℤ) :
    ∏ j : Fin (d + 1), x j ^ (m j + n j)
      = (∏ j : Fin (d + 1), x j ^ m j) * ∏ j : Fin (d + 1), x j ^ n j := by sorry
