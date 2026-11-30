-- Prove2me | Theorems.hex_9e.hex_3f.Thm_GlobalTheory_T_frame_isotropic_orthonormal
-- name    : GlobalTheory.T.frame_isotropic_orthonormal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T02:56:43.57407+00:00
-- url     : https://prove2.me/theorems/9e3fd205-857a-5ba0-ad34-31a71eb79ba3
-- title:
--   T: frame isotropic orthonormal
-- statement:
--   The T construction uses the frame isotropic orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FrameIsotropicOrthonormalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FrameIsotropicOrthonormalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_94.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frame_isotropic_orthonormal : ∀ k r : ℕ, 1 ≤ k → (frame k r)ᴴ * frame k r = 1 ∧ (frame k r)ᴴ * Hpk k r * frame k r = 0 := by sorry
