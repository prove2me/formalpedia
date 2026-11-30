-- Prove2me | Theorems.hex_87.hex_bb.Thm_GlobalTheory_SupLaw_Model_exists_pow
-- name    : GlobalTheory.SupLaw.Model.exists_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:22:43.601549+00:00
-- url     : https://prove2.me/theorems/87bb2139-9ff4-578f-bfbb-f7c8affd248c
-- title:
--   Model: exists pow
-- statement:
--   The Model construction uses the exists pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L214-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L214-L221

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
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)

theorem GlobalTheory.SupLaw.Model.exists_pow (i : D.ntw.Tw) (j : ℕ) (f : Pt D j → KK D i) :
    ∃ c : ℕ, ((D.ntw.l i : D.ntw.O i) ^ c) • f ∈ LinearMap.range (intF D i j) := by sorry
