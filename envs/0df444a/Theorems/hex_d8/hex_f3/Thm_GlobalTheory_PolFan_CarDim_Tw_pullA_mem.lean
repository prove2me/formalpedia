-- Prove2me | Theorems.hex_d8.hex_f3.Thm_GlobalTheory_PolFan_CarDim_Tw_pullA_mem
-- name    : GlobalTheory.PolFan.CarDim.Tw.pullA_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:45.707564+00:00
-- url     : https://prove2.me/theorems/d8f3a6aa-4380-58b3-8292-d9f85e30ee44
-- title:
--   Tw: pull A mem
-- statement:
--   The Tw construction uses the pull A mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L61-L63

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_16.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimInvFunHostFixingAutInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
open GlobalTheory.PolFan.CarDim.Tw
variable {O : Type} [CommRing O] {bar : O → O} {σ : O ≃+* O} {ψ : InvFun O}
  {Y Y' : Type} [AddCommGroup Y] [Module O Y] [AddCommGroup Y'] [Module O Y']

theorem GlobalTheory.PolFan.CarDim.Tw.pullA_mem (hc : ∀ a, σ (bar a) = bar (σ a)) {τ : Y' ≃+ Y} (hτ : ∀ (a : O) (y : Y'), τ (a • y) = σ a • τ y)
    {β : LinearMap.BilinForm ℤ Y} (h : β ∈ balForms bar Y) : pullA τ β ∈ balForms bar Y' := by sorry
