-- Prove2me | Theorems.hex_98.hex_86.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_pOf_herm
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.pOf_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:45:36.444773+00:00
-- url     : https://prove2.me/theorems/98860059-8328-5fb8-9354-e3ea065b3cb9
-- title:
--   Cartan Cosh Power: p Of herm
-- statement:
--   The Cartan Cosh Power construction uses the p Of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L50-L51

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.pOf_herm {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) : (pOf B).IsHermitian := by sorry
