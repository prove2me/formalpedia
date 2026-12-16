-- Prove2me | Theorems.hex_7b.hex_83.Thm_GlobalTheory_PolFan_CarDim_Tw_cdimSet_subset
-- name    : GlobalTheory.PolFan.CarDim.Tw.cdimSet_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:14.589983+00:00
-- url     : https://prove2.me/theorems/7b8341bb-d8e2-51cb-944b-866b256aebb8
-- title:
--   Tw: cdim Set subset
-- statement:
--   The Tw construction uses the cdim Set subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L183-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L183-L191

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
  {Y Y' : Type} [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [AddCommGroup Y'] [Module O Y'] [Module.Finite O Y']

theorem GlobalTheory.PolFan.CarDim.Tw.cdimSet_subset (hc : ∀ a, σ (bar a) = bar (σ a)) (hev : TwEval σ ψ) {τ : Y' ≃+ Y}
    (hτ : ∀ (a : O) (y : Y'), τ (a • y) = σ a • τ y) (β : LinearMap.BilinForm ℤ Y) :
    cdimSet bar ψ Y (orad β) β ⊆ cdimSet bar ψ Y' (orad (pullA τ β)) (pullA τ β) := by sorry
