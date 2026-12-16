-- Prove2me | Theorems.hex_6c.hex_4f.Thm_GlobalTheory_PolFan_OrbMark_orbFun_eval_eq_zero_or_one
-- name    : GlobalTheory.PolFan.OrbMark.orbFun_eval_eq_zero_or_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:59:28.351+00:00
-- url     : https://prove2.me/theorems/6c4ffac2-d923-50fc-877f-1f90b29b76cb
-- title:
--   Orb Mark: orb Fun eval eq zero or one
-- statement:
--   The Orb Mark construction uses the orb Fun eval eq zero or one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfIsOrbFormConst.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfIsOrbFormConst.lean#L137-L143

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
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
open GlobalTheory.PolFan.OrbMark
variable (O : Type) [CommRing O] {X₀ : Type} [AddCommGroup X₀] [Module O X₀]
variable {O}

theorem GlobalTheory.PolFan.OrbMark.orbFun_eval_eq_zero_or_one (w0 : O) (v : LinearMap.BilinForm ℤ X₀) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] (B : X → X → ℝ) : (orbFun O w0 v).eval X B = 0 ∨ (orbFun O w0 v).eval X B = 1 := by sorry
