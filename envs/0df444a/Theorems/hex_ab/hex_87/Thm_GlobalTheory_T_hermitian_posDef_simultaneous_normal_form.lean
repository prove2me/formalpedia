-- Prove2me | Theorems.hex_ab.hex_87.Thm_GlobalTheory_T_hermitian_posDef_simultaneous_normal_form
-- name    : GlobalTheory.T.hermitian_posDef_simultaneous_normal_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:08.030882+00:00
-- url     : https://prove2.me/theorems/ab87056a-5890-5af0-8ae4-010821899053
-- title:
--   T: hermitian pos Def simultaneous normal form
-- statement:
--   The T construction uses the hermitian pos Def simultaneous normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianPosDefSimultaneousNormalFormStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianPosDefSimultaneousNormalFormStatement.lean#L6-L11

import Mathlib
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPosDefSimultaneousNormalForm
import Mathlib
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPosDefSimultaneousNormalFormStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_posDef_simultaneous_normal_form : ∀ {n : ℕ} {J P : Matrix (Fin n) (Fin n) ℂ}, J.IsHermitian → J.det ≠ 0 → P.IsHermitian →
    (∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ P *ᵥ x).re) →
    ∃ (ε : Fin n → Bool) (Q : GL (Fin n) ℂ), Q.1ᴴ * J * Q.1 = Matrix.diagonal (fun i => if ε i then 1 else -1) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℂ, gᴴ * P * g = P → gᴴ * J * g = J →
        ((Q⁻¹).1 * g * Q.1)ᴴ * ((Q⁻¹).1 * g * Q.1) = 1 := by sorry
