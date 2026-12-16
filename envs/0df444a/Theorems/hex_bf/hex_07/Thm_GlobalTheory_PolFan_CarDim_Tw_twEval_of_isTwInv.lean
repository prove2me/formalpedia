-- Prove2me | Theorems.hex_bf.hex_07.Thm_GlobalTheory_PolFan_CarDim_Tw_twEval_of_isTwInv
-- name    : GlobalTheory.PolFan.CarDim.Tw.twEval_of_isTwInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:49.410808+00:00
-- url     : https://prove2.me/theorems/bf079070-75fb-553e-b7f5-44549a70471b
-- title:
--   Tw: tw Eval of is Tw Inv
-- statement:
--   The Tw construction uses the tw Eval of is Tw Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L199-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L199-L223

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

theorem GlobalTheory.PolFan.CarDim.Tw.twEval_of_isTwInv {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {ψ : InvFun (𝓞 E)}
    (htw : IsTwInv H ψ) {σ : 𝓞 E ≃+* 𝓞 E} (hσ : σ H.w0 = H.w0) : TwEval σ ψ := by sorry
