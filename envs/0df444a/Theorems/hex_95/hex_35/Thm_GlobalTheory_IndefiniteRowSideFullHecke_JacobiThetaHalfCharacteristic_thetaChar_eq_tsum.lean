-- Prove2me | Theorems.hex_95.hex_35.Thm_GlobalTheory_IndefiniteRowSideFullHecke_JacobiThetaHalfCharacteristic_thetaChar_eq_tsum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic.thetaChar_eq_tsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:40.903942+00:00
-- url     : https://prove2.me/theorems/95359230-0166-591e-ab90-5727bf9b7924
-- title:
--   Jacobi Theta Half Characteristic: theta Char eq tsum
-- statement:
--   The Jacobi Theta Half Characteristic construction uses the theta Char eq tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/JacobiThetaHalfCharacteristic.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/JacobiThetaHalfCharacteristic.lean#L28-L36

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic
open Complex GlobalTheory.Glob.IntegralWittCoefficients

theorem GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic.thetaChar_eq_tsum (a b : Fin 2) (z τ : ℂ) :
    thetaChar a b z τ = ∑' n : ℤ, cexp ((Real.pi : ℂ) * I * ((n : ℂ) + ((a : ℕ) : ℂ) / 2) ^ 2 * τ +
      2 * (Real.pi : ℂ) * I * ((n : ℂ) + ((a : ℕ) : ℂ) / 2) * (z + ((b : ℕ) : ℂ) / 2)) := by sorry
