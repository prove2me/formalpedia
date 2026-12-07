-- Prove2me | Theorems.hex_4f.hex_45.Thm_GlobalTheory_LTOmega_trunc_comm
-- name    : GlobalTheory.LTOmega.trunc_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:54:27.742488+00:00
-- url     : https://prove2.me/theorems/4f45917d-f4a5-5d73-9fc7-2d63ab49f1f4
-- title:
--   LTOmega: trunc comm
-- statement:
--   The LTOmega construction uses the trunc comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L109-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodGaloisExpansion.lean#L109-L135

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_AcrisK_Ev_subst
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_DiscEval_IsEval_subst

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

theorem GlobalTheory.LTOmega.trunc_comm {π : R} {q : ℕ} (hq : q ≠ 0) {φ : R⟦X⟧}
    (h : C π * φ + φ ^ q = subst (C π * X + X ^ q : R⟦X⟧) φ) (n : ℕ) (w : A) :
    w ^ n ∣ (algebraMap R A π * Polynomial.aeval w (trunc n φ) + Polynomial.aeval w (trunc n φ) ^ q) -
      Polynomial.aeval (algebraMap R A π * w + w ^ q) (trunc n φ) := by sorry
