-- Prove2me | Theorems.hex_51.hex_eb.Thm_GlobalTheory_T_markedOrbit_form_primitive
-- name    : GlobalTheory.T.markedOrbit_form_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:53:20.89439+00:00
-- url     : https://prove2.me/theorems/51eb4181-b8a1-5a65-ba83-65c3a88d7d0f
-- title:
--   T: marked Orbit form primitive
-- statement:
--   The T construction uses the marked Orbit form primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedOrbitFormPrimitiveStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedOrbitFormPrimitiveStatement.lean#L6-L9

import Mathlib
import Definitions.hex_7e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedOrbitFormPrimitive
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedOrbitFormPrimitiveStatement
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

theorem GlobalTheory.T.markedOrbit_form_primitive : ∀ {O : Type} [CommRing O] (bar : O → O) (w0 : O) {X₀ : Type} [AddCommGroup X₀] [Module O X₀] (v : LinearMap.BilinForm ℤ X₀) (hv : v ∈ balForms bar X₀), IsPrim bar (⟨v, hv⟩ : balForms bar X₀) →
  ∀ {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] (β : LinearMap.BilinForm ℤ X), (OrbMark.orbFun O w0 v).evalZ β = 1 →
    ∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = β → k = 1 := by sorry
