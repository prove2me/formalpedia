-- Prove2me | Theorems.hex_d7.hex_02.Thm_GlobalTheory_SupLaw_Model_not_hkComm
-- name    : GlobalTheory.SupLaw.Model.not_hkComm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:05:46.500603+00:00
-- url     : https://prove2.me/theorems/d7020451-ebe9-49e5-9a18-467e5df5b29d
-- title:
--   Model: not hk Comm
-- statement:
--   The Model construction uses the not hk Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L335-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L335-L343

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

theorem GlobalTheory.SupLaw.Model.not_hkComm (i : D.ntw.Tw) (hi : D.ntw.NonzeroIndexPlace i) (P) (hP : HkIdx (D := D) i 1 P) (g₀ g₁ : G0g D.nd) (hg : g₀ ≠ g₁) :
    ¬ HkComm (rec D (fun i j k _ => if k = 1 then unitOp D i j g₁ g₀ else unitOp D i j g₀ g₁) s) := by sorry
