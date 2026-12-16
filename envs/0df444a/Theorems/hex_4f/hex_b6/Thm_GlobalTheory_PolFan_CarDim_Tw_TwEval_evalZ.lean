-- Prove2me | Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ
-- name    : GlobalTheory.PolFan.CarDim.Tw.TwEval.evalZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:02:21.479481+00:00
-- url     : https://prove2.me/theorems/4fb69a41-2758-52ec-820b-54290ddb9d7f
-- title:
--   Tw Eval: eval Z
-- statement:
--   The Tw Eval construction uses the eval Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L80-L83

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

theorem GlobalTheory.PolFan.CarDim.Tw.TwEval.evalZ (h : TwEval σ ψ) [Module.Finite O Y] [Module.Finite O Y'] {τ : Y' ≃+ Y}
    (hτ : ∀ (a : O) (y : Y'), τ (a • y) = σ a • τ y) (β : LinearMap.BilinForm ℤ Y) :
    ψ.evalZ (pullA τ β) = ψ.evalZ β := by sorry
