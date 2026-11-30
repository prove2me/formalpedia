-- Prove2me | Theorems.hex_68.hex_39.Thm_GlobalTheory_ThetaMetInv_theta_metric_invariance
-- name    : GlobalTheory.ThetaMetInv.theta_metric_invariance
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:09.942266+00:00
-- url     : https://prove2.me/theorems/68398f85-7533-54ca-b74b-2a47ab268e91
-- title:
--   Theta Met Inv: theta metric invariance
-- statement:
--   The Theta Met Inv construction uses the theta metric invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorNormInvariance.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorNormInvariance.lean#L9-L44

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_53.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNormInvariance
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
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetInv

theorem GlobalTheory.ThetaMetInv.theta_metric_invariance {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : GlobalTheory.IsSiegel τ)
    (l : Fl g) (z : Fin g → ℂ) :
    Real.exp (-2 * π * ((fun i => ((z + per τ l) i).im) ⬝ᵥ (((τ.map Complex.im)⁻¹) *ᵥ
      fun i => ((z + per τ l) i).im))) *
      ‖Complex.exp (2 * π * Complex.I * thetaExp τ l z)‖ ^ 2 =
    Real.exp (-2 * π * ((fun i => (z i).im) ⬝ᵥ (((τ.map Complex.im)⁻¹) *ᵥ
      fun i => (z i).im))) := by sorry
