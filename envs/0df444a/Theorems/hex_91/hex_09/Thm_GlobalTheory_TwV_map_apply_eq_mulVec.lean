-- Prove2me | Theorems.hex_91.hex_09.Thm_GlobalTheory_TwV_map_apply_eq_mulVec
-- name    : GlobalTheory.TwV.map_apply_eq_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:44:39.648478+00:00
-- url     : https://prove2.me/theorems/91095e1b-ba08-5115-8571-ac0c512e9099
-- title:
--   Tw V: map apply eq mul Vec
-- statement:
--   The Tw V construction uses the map apply eq mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapApplyEqMulVec.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapApplyEqMulVec.lean#L9-L14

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

theorem GlobalTheory.TwV.map_apply_eq_mulVec {E K : Type} [Field E] [Field K] (ρ : E →+* K) {N n : ℕ}
    (f : (Fin N → E) →ₗ[E] (Fin n → E)) (x : Fin N → E) :
    (fun k => ρ (f x k)) = ((LinearMap.toMatrix' f).map ρ) *ᵥ (fun k => ρ (x k)) := by sorry
