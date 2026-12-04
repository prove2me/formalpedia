-- Prove2me | Theorems.hex_6c.hex_0c.Thm_GlobalTheory_LeviCut_StepScalarProof_phi_adjF_pow
-- name    : GlobalTheory.LeviCut.StepScalarProof.phi_adjF_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:40.163641+00:00
-- url     : https://prove2.me/theorems/6c0c6d36-b67f-5f9b-9875-1217f5457d55
-- title:
--   Step Scalar Proof: phi adj F pow
-- statement:
--   The Step Scalar Proof construction uses the phi adj F pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorValueHighestWeightVector.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorValueHighestWeightVector.lean#L75-L85

import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_41.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorValueHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.StepScalarProof.phi_adjF_pow (F : Module.End ℚ V) (φ : V →ₗ[ℚ] ℚ) (hφ : ∀ x, φ (F x) = 0) :
    ∀ (k : ℕ) (S : Module.End ℚ V) (y : V), φ ((((adj F) ^ k) S) y) = (-1 : ℚ) ^ k * φ (S ((F ^ k) y)) := by sorry
