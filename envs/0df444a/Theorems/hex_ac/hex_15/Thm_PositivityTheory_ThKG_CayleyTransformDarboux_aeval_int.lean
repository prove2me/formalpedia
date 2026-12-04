-- Prove2me | Theorems.hex_ac.hex_15.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_aeval_int
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.aeval_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:49:11.969236+00:00
-- url     : https://prove2.me/theorems/ac15206e-3d6d-5da1-a828-6b2ffa7a24bd
-- title:
--   Cayley Transform Darboux: aeval int
-- statement:
--   The Cayley Transform Darboux construction uses the aeval int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L28-L35

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.aeval_int {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] {C : Module.End ℂ M}
    {C' : Module.End ℂ M'} (φ : M →ₗ[ℂ] M') (h : ∀ x, φ (C x) = C' (φ x)) (p : ℂ[X]) (x : M) :
    φ (aeval C p x) = aeval C' p (φ x) := by sorry
