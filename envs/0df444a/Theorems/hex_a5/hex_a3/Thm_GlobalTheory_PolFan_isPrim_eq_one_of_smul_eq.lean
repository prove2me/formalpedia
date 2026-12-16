-- Prove2me | Theorems.hex_a5.hex_a3.Thm_GlobalTheory_PolFan_isPrim_eq_one_of_smul_eq
-- name    : GlobalTheory.PolFan.isPrim_eq_one_of_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:32:34.304888+00:00
-- url     : https://prove2.me/theorems/a5a3322b-8f42-5f5f-a7cd-48ec27fd6c82
-- title:
--   Pol Fan: is Prim eq one of smul eq
-- statement:
--   The Pol Fan construction uses the is Prim eq one of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPrimitiveBalancedFormPrimitiveAmongIntForms.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPrimitiveBalancedFormPrimitiveAmongIntForms.lean#L8-L30

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveBalancedFormPrimitiveAmongIntForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.isPrim_eq_one_of_smul_eq : ∀ {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X] (β : LinearMap.BilinForm ℤ X) (hβ : β ∈ balForms bar X), IsPrim bar (⟨β, hβ⟩ : balForms bar X) →
  ∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = β → k = 1 := by sorry
