-- Prove2me | Theorems.hex_5c.hex_d3.Thm_DeletionCode_RelationSavings_savings_indexed
-- name    : DeletionCode.RelationSavings.savings_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:23:09.320781+00:00
-- url     : https://prove2.me/theorems/5cd3d43b-3437-4cb7-9432-cb2ea759c2cb
-- title:
--   Relation Savings: savings indexed
-- statement:
--   Indexed form of the savings lemma; the bound counts the supplied labels.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/RelationSavings.lean#L90-L104
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/RelationSavings.lean#L90-L104

import Definitions.hex_9e.hex_f7.Def_DeletionCode_CatalogueFamily
import Definitions.hex_6b.hex_11.Def_DeletionCode_ComponentFibers
import Definitions.hex_6a.hex_61.Def_DeletionCode_RelationSupport
import Definitions.hex_d5.hex_77.Def_DeletionCode_SupportInclusion
import Definitions.hex_50.hex_5c.Def_DeletionCode_RelationSavings
set_option autoImplicit true
open DeletionCode DeletionCode.RelationSavings
open HeaderRecovery SignedSupport RuleReconstruction RuleSetGraph SupportComponents
open SignedRuleCount ConnectedBlocks CatalogueFamily ComponentFibers SupportInclusion
open scoped BigOperators
variable {t k R : ℕ} {G : Fin R → Gram (windowLength k) → ℤ}

theorem DeletionCode.RelationSavings.savings_indexed (G : Fin R → Gram (windowLength k) → ℤ)
    (hcat : ∀ r, CatalogueRule t k (G r))
    (w : Gram (windowLength k) → ℤ) (hw : CatalogueRule t k w)
    (a : Fin R → ℚ) (ha : ∀ r, a r ≠ 0)
    (hrel : RelationSupport.Relation G w a) :
    componentCount (Finset.univ.image G) ≤ t * R + t := by sorry
