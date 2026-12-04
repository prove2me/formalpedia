-- Prove2me | Theorems.hex_8d.hex_2f.Thm_GlobalTheory_CocLift_constantCoeff_threeGroupsFirstVariables_eq_zero
-- name    : GlobalTheory.CocLift.constantCoeff_threeGroupsFirstVariables_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:03:43.881553+00:00
-- url     : https://prove2.me/theorems/8d2fe16d-41ef-5545-bc3b-13f5a9c7b1f8
-- title:
--   Coc Lift: constant Coeff three Groups First Variables eq zero
-- statement:
--   The Coc Lift construction uses the constant Coeff three Groups First Variables eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleModIdealEqCoboundaryQuasiLog.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleModIdealEqCoboundaryQuasiLog.lean#L38-L38

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CocLift
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}

theorem GlobalTheory.CocLift.constantCoeff_threeGroupsFirstVariables_eq_zero : ∀ i, constantCoeff (x1 (R := R) (d := d) i) = 0 := by sorry
