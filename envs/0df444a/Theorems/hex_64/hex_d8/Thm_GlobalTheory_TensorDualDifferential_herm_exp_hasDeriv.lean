-- Prove2me | Theorems.hex_64.hex_d8.Thm_GlobalTheory_TensorDualDifferential_herm_exp_hasDeriv
-- name    : GlobalTheory.TensorDualDifferential.herm_exp_hasDeriv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:55:19.198707+00:00
-- url     : https://prove2.me/theorems/64d8bc23-8006-5acc-8ede-149d6c4f2fbb
-- title:
--   Tensor Dual Differential: herm exp has Deriv
-- statement:
--   The Tensor Dual Differential construction uses the herm exp has Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HermExpHasDeriv.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HermExpHasDeriv.lean#L20-L25

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermExpHasDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
noncomputable section
open GlobalTheory GlobalTheory.TensorDualDifferential
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.TensorDualDifferential.herm_exp_hasDeriv {n : ℕ} (H X : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => herm H (NormedSpace.exp ((t : ℂ) • X) *ᵥ v) w) (herm H (X *ᵥ v) w) 0 := by sorry
