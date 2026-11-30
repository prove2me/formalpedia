-- Prove2me | Theorems.hex_af.hex_cb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_coshPow_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.coshPow_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:28:25.953532+00:00
-- url     : https://prove2.me/theorems/afcb9bb8-459e-5ca4-b689-1aef89cba86e
-- title:
--   Cartan Cosh Power: cosh Pow pos
-- statement:
--   The Cartan Cosh Power construction uses the cosh Pow pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L198-L199

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible

theorem GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.coshPow_pos {p q : ℕ} (c : ℝ) (g : UpqT p q) : 0 < coshPow c g := by sorry
