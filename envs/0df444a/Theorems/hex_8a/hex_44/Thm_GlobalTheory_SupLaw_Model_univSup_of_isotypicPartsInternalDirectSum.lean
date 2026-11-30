-- Prove2me | Theorems.hex_8a.hex_44.Thm_GlobalTheory_SupLaw_Model_univSup_of_isotypicPartsInternalDirectSum
-- name    : GlobalTheory.SupLaw.Model.univSup_of_isotypicPartsInternalDirectSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:57.136683+00:00
-- url     : https://prove2.me/theorems/8a441ce0-acb6-531d-9651-de9ee65f0b8c
-- title:
--   Model: univ Sup of isotypic Parts Internal Direct Sum
-- statement:
--   The Model construction uses the univ Sup of isotypic Parts Internal Direct Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L37-L38

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)

theorem GlobalTheory.SupLaw.Model.univSup_of_isotypicPartsInternalDirectSum (E : XD D) (h : IsotypicPartsInternalDirectSum D.nexp E) : UnivSup D E := by sorry
