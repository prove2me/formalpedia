-- Prove2me | Theorems.hex_cf.hex_93.Thm_GlobalTheory_PolFan_CarDim_Tw_bar_comm
-- name    : GlobalTheory.PolFan.CarDim.Tw.bar_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:05:19.502393+00:00
-- url     : https://prove2.me/theorems/cf93aafa-82f0-5c15-aa73-27cb8c9c1da4
-- title:
--   Tw: bar comm
-- statement:
--   The Tw construction uses the bar comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierDimInvFunHostFixingAutInvariant.lean#L13-L25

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

theorem GlobalTheory.PolFan.CarDim.Tw.bar_comm {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (σ : 𝓞 E ≃+* 𝓞 E) (a : 𝓞 E) :
    σ (H.bar a) = H.bar (σ a) := by sorry
