-- Prove2me | Theorems.hex_b3.hex_70.Thm_GlobalTheory_LTOmega_dvd_aeval_sub
-- name    : GlobalTheory.LTOmega.dvd_aeval_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:32.432555+00:00
-- url     : https://prove2.me/theorems/b3703810-453c-5b41-894e-7b1e854c7eef
-- title:
--   LTOmega: dvd aeval sub
-- statement:
--   The LTOmega construction uses the dvd aeval sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L94-L102

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTOmega
open PowerSeries
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem GlobalTheory.LTOmega.dvd_aeval_sub {p r : Polynomial R} {n : ℕ} (h : (X : R⟦X⟧) ^ n ∣ (p : R⟦X⟧) - (r : R⟦X⟧)) (w : A) :
    w ^ n ∣ Polynomial.aeval w p - Polynomial.aeval w r := by sorry
