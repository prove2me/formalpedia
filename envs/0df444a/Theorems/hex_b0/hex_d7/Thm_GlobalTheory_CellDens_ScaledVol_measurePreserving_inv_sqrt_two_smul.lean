-- Prove2me | Theorems.hex_b0.hex_d7.Thm_GlobalTheory_CellDens_ScaledVol_measurePreserving_inv_sqrt_two_smul
-- name    : GlobalTheory.CellDens.ScaledVol.measurePreserving_inv_sqrt_two_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:01.389312+00:00
-- url     : https://prove2.me/theorems/b0d78e9e-3491-5811-9fdf-c2a5408cb860
-- title:
--   Scaled Vol: measure Preserving inv sqrt two smul
-- statement:
--   The Scaled Vol construction uses the measure Preserving inv sqrt two smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeImageOfSqrtTwoIsometricLinearEquiv.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeImageOfSqrtTwoIsometricLinearEquiv.lean#L12-L21

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeImageOfSqrtTwoIsometricLinearEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.ScaledVol

theorem GlobalTheory.CellDens.ScaledVol.measurePreserving_inv_sqrt_two_smul (r : ℕ) :
    MeasurePreserving (fun y : Fin r → ℂ => (√2 : ℝ)⁻¹ • y) volume
      (((2 : ℝ≥0∞) ^ r) • volume) := by sorry
