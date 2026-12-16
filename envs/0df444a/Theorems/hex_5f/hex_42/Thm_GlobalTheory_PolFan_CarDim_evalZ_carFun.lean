-- Prove2me | Theorems.hex_5f.hex_42.Thm_GlobalTheory_PolFan_CarDim_evalZ_carFun
-- name    : GlobalTheory.PolFan.CarDim.evalZ_carFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:23.13648+00:00
-- url     : https://prove2.me/theorems/5f42a516-4d8a-5bf0-9eb7-4c0356bd102f
-- title:
--   Car Dim: eval Z car Fun
-- statement:
--   The Car Dim construction uses the eval Z car Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullLinInjective.lean#L196-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullLinInjective.lean#L196-L210

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.CarDim
variable {O : Type} [CommRing O] (bar : O → O) (ψ : InvFun O)
variable {bar ψ}

theorem GlobalTheory.PolFan.CarDim.evalZ_carFun {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] {β : LinearMap.BilinForm ℤ X}
    (hβ : β ∈ balForms bar X) (hp : ∀ y, 0 ≤ β y y) :
    (carFun bar ψ).evalZ β = cdimQ bar ψ X (orad β) β := by sorry
