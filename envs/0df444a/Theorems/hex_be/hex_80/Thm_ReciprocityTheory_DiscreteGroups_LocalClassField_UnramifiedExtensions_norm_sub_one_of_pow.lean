-- Prove2me | Theorems.hex_be.hex_80.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_norm_sub_one_of_pow
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.norm_sub_one_of_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T10:58:40.840374+00:00
-- url     : https://prove2.me/theorems/be80da0b-3096-4c41-b5ff-33871aa92a60
-- title:
--   Unramified Extensions: norm sub one of pow
-- statement:
--   The Unramified Extensions construction uses the norm sub one of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormSubEqOneOfPowEqOne.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormSubEqOneOfPowEqOne.lean#L138-L140

import Definitions.hex_77.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrDefs
import Definitions.hex_0a.hex_93.Def_Lemmata_PadicNatCastNorm_NormNatCastOfNotDvd
import Definitions.hex_28.hex_bb.Def_Lemmata_FirstBlockLemmaC_Imports
import Definitions.hex_3d.hex_b5.Def_Lemmata_FirstBlockLemmaD_Imports
import Definitions.hex_10.hex_98.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormSubEqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
open _root_.Neutral.B1 ReciprocityTheory.DiscreteGroups.LocalClassField
variable {p : ℕ} [Fact p.Prime]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.norm_sub_one_of_pow {m : ℕ} (hm : ¬ p ∣ m) {η : PadicAlgCl p} (hη : η ^ m = 1) (h : η ≠ 1) :
    ‖η - 1‖ = 1 := by sorry
