-- Prove2me | Theorems.hex_5f.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_isCartan_cartanB
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.isCartan_cartanB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:28:25.033684+00:00
-- url     : https://prove2.me/theorems/5f9b7149-4fe6-55c1-982c-18bd77d33914
-- title:
--   Cartan Cosh Power: is Cartan cartan B
-- statement:
--   The Cartan Cosh Power construction uses the is Cartan cartan B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L78-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L78-L192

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
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.isCartan_cartanB {p q : ℕ} (g : UpqT p q) : IsCartan g (cartanB g) := by sorry
