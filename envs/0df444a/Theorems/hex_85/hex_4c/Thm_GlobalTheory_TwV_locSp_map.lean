-- Prove2me | Theorems.hex_85.hex_4c.Thm_GlobalTheory_TwV_locSp_map
-- name    : GlobalTheory.TwV.locSp_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:43:29.206883+00:00
-- url     : https://prove2.me/theorems/854c8543-7376-52f6-b721-563046bf5cd1
-- title:
--   Tw V: loc Sp map
-- statement:
--   The Tw V construction uses the loc Sp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapApplyEqMulVec.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapApplyEqMulVec.lean#L16-L24

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapApplyEqMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TwV
open NumberField
open scoped Matrix

theorem GlobalTheory.TwV.locSp_map {E : Type} [Field E] [NumberField E] (W K : Type) [CommRing W] [Field K] [Algebra W K]
    (ρ : E →+* K) {N n : ℕ} (f : (Fin N → E) →ₗ[E] (Fin n → E)) (Λ : Submodule (𝓞 E) (Fin N → E)) :
    locSp W ρ (Λ.map (f.restrictScalars (𝓞 E))) =
      (locSp W ρ Λ).map ((((LinearMap.toMatrix' f).map ρ).mulVecLin).restrictScalars W) := by sorry
