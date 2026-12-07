-- Prove2me | Theorems.hex_86.hex_ae.Thm_GlobalTheory_T_norm_minpoly_coeff_zero_pow_of_pow_eq_neg_prime
-- name    : GlobalTheory.T.norm_minpoly_coeff_zero_pow_of_pow_eq_neg_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:52.931879+00:00
-- url     : https://prove2.me/theorems/86ae21cf-d20c-51ad-893f-c4a15820eb12
-- title:
--   T: norm minpoly coeff zero pow of pow eq neg prime
-- statement:
--   The T construction uses the norm minpoly coeff zero pow of pow eq neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormMinpolyCoeffZeroPowOfPowEqNegStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormMinpolyCoeffZeroPowOfPowEqNegStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMinpolyCoeffZeroPowOfPowEqNeg
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMinpolyCoeffZeroPowOfPowEqNegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_minpoly_coeff_zero_pow_of_pow_eq_neg_prime : ∀ (l : ℕ) [Fact l.Prime] (F : IntermediateField ℚ_[l] (Om l)) (N : ℕ) (x : Om l), 0 < N → x ^ N = -(l : Om l) → ‖(((minpoly F x).coeff 0 : F) : Om l)‖ ^ N = ((l : ℝ)⁻¹) ^ (minpoly F x).natDegree := by sorry
