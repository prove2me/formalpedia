-- Prove2me | Theorems.hex_8e.hex_58.Thm_GlobalTheory_OrbFinAf_pow_indep_tensor
-- name    : GlobalTheory.OrbFinAf.pow_indep_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:25:55.427899+00:00
-- url     : https://prove2.me/theorems/8e5820fd-c53b-5f86-b484-7198b9c0674c
-- title:
--   Orb Fin Af: pow indep tensor
-- statement:
--   The Orb Fin Af construction uses the pow indep tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowersLinearIndependentOverLocalTensorCenter.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowersLinearIndependentOverLocalTensorCenter.lean#L12-L51

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowersLinearIndependentOverLocalTensorCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.pow_indep_tensor : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (γ : G.C), (minpoly G.F γ).natDegree = G.n →
    ∀ (v : AwayP p) (c : Fin G.n → Qv v ⊗[ℚ] G.F),
      ∑ i, iotaF G v (c i) * (1 : Qv v) ⊗ₜ[ℚ] γ ^ (i : ℕ) = 0 → c = 0 := by sorry
