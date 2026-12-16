-- Prove2me | Theorems.hex_ba.hex_d1.Thm_GlobalTheory_T_isPrimitiveBalancedForm_primitive_among_intForms
-- name    : GlobalTheory.T.isPrimitiveBalancedForm_primitive_among_intForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:52.571434+00:00
-- url     : https://prove2.me/theorems/bad197fb-64bb-5113-9973-70b005fdc7f0
-- title:
--   T: is Primitive Balanced Form primitive among int Forms
-- statement:
--   The T construction uses the is Primitive Balanced Form primitive among int Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPrimitiveBalancedFormPrimitiveAmongIntFormsStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPrimitiveBalancedFormPrimitiveAmongIntFormsStatement.lean#L6-L8

import Mathlib
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveBalancedFormPrimitiveAmongIntForms
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_6d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveBalancedFormPrimitiveAmongIntFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPrimitiveBalancedForm_primitive_among_intForms : ∀ {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X] (β : LinearMap.BilinForm ℤ X) (hβ : β ∈ balForms bar X), IsPrim bar (⟨β, hβ⟩ : balForms bar X) →
  ∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = β → k = 1 := by sorry
