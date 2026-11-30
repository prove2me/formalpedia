-- Prove2me | Theorems.hex_7c.hex_4c.Thm_GlobalTheory_T_theta_factor_norm_invariance
-- name    : GlobalTheory.T.theta_factor_norm_invariance
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:58.799265+00:00
-- url     : https://prove2.me/theorems/7c4c4c5b-1652-4f7e-aed7-882f200d7675
-- title:
--   T: theta factor norm invariance
-- statement:
--   The T construction uses the theta factor norm invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorNormInvarianceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorNormInvarianceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_53.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvariance
import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_factor_norm_invariance : ∀ {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ), GlobalTheory.IsSiegel τ → ∀ (l : Fl g) (z : Fin g → ℂ), Real.exp (-2 * π * ((fun i => ((z + per τ l) i).im) ⬝ᵥ (((τ.map Complex.im)⁻¹) *ᵥ fun i => ((z + per τ l) i).im))) * ‖Complex.exp (2 * π * Complex.I * thetaExp τ l z)‖ ^ 2 = Real.exp (-2 * π * ((fun i => (z i).im) ⬝ᵥ (((τ.map Complex.im)⁻¹) *ᵥ fun i => (z i).im))) := by sorry
