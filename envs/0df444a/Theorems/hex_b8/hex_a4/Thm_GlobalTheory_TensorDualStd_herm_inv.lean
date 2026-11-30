-- Prove2me | Theorems.hex_b8.hex_a4.Thm_GlobalTheory_TensorDualStd_herm_inv
-- name    : GlobalTheory.TensorDualStd.herm_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:15:22.4301+00:00
-- url     : https://prove2.me/theorems/b8a4a262-0a38-5096-bab7-45f128d26d92
-- title:
--   Tensor Dual Std: herm inv
-- statement:
--   The Tensor Dual Std construction uses the herm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorOpContinuousOn.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorOpContinuousOn.lean#L80-L84

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_3b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorOpContinuousOn
import Theorems.hex_20.hex_8e.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
open Formalism.REAL (qdet GlRel IsHW)
noncomputable section
open GlobalTheory GlobalTheory.TensorDualStd
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}

theorem GlobalTheory.TensorDualStd.herm_inv {h : Mx k r} (hh : h ∈ UWset k r z) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (h *ᵥ v) (h *ᵥ w) = herm (Hpk k r) v w := by sorry
