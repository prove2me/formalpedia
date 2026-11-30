-- Prove2me | Theorems.hex_84.hex_e8.Thm_GlobalTheory_CM_CMLat_exists_cyclotomic
-- name    : GlobalTheory.CM.CMLat.exists_cyclotomic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:19:44.903673+00:00
-- url     : https://prove2.me/theorems/84e8d079-f901-5ed1-a264-e9daeed99589
-- title:
--   CMLat: exists cyclotomic
-- statement:
--   The CMLat construction uses the exists cyclotomic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/ExistsIsThetaDegOfIsLocalModel.lean#L261-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/ExistsIsThetaDegOfIsLocalModel.lean#L261-L271

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CM.CMLat
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}

theorem GlobalTheory.CM.CMLat.exists_cyclotomic (p q : ℕ) (h : p + q = 1) :
    ∃ (D : Datum CyclotomicTwentyEight.host) (g : ℕ) (ty : Fin g → (CyclotomicTwentyEight.CyclotomicFieldTwentyEight →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ))
      (hP : IsPeriod D ty Pe) (Z : CMLat hP D.p D.q), D.p = p ∧ D.q = q ∧ IsTypeFn CyclotomicTwentyEight.host D.p D.q ty ∧
      Nontrivial D.La ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by sorry
