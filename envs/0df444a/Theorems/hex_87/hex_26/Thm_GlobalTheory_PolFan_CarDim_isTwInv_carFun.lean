-- Prove2me | Theorems.hex_87.hex_26.Thm_GlobalTheory_PolFan_CarDim_isTwInv_carFun
-- name    : GlobalTheory.PolFan.CarDim.isTwInv_carFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:49.47958+00:00
-- url     : https://prove2.me/theorems/87263615-b91a-5cb6-be59-c894506a316c
-- title:
--   Car Dim: is Tw Inv car Fun
-- statement:
--   The Car Dim construction uses the is Tw Inv car Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L227-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L227-L261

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

theorem GlobalTheory.PolFan.CarDim.isTwInv_carFun : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ψ : InvFun (𝓞 E)),
    IsTwInv H ψ → IsTwInv H (carFun H.bar ψ) := by sorry
