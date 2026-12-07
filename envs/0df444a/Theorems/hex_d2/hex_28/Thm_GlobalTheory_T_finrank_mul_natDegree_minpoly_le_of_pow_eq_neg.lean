-- Prove2me | Theorems.hex_d2.hex_28.Thm_GlobalTheory_T_finrank_mul_natDegree_minpoly_le_of_pow_eq_neg
-- name    : GlobalTheory.T.finrank_mul_natDegree_minpoly_le_of_pow_eq_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:45.505881+00:00
-- url     : https://prove2.me/theorems/d228b531-14e5-5b8e-b311-7b28d8c5a56c
-- title:
--   T: finrank mul nat Degree minpoly le of pow eq neg
-- statement:
--   The T construction uses the finrank mul nat Degree minpoly le of pow eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankMulMinpolyNatDegreeLeOfPowEqNegStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankMulMinpolyNatDegreeLeOfPowEqNegStatement.lean#L11-L12

import Mathlib
import Definitions.hex_4f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulMinpolyNatDegreeLeOfPowEqNeg
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_2e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulMinpolyNatDegreeLeOfPowEqNegStatement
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

theorem GlobalTheory.T.finrank_mul_natDegree_minpoly_le_of_pow_eq_neg : ∀ (l : ℕ) [Fact l.Prime] (F : IntermediateField ℚ_[l] (Om l)) (N : ℕ) (x : Om l), 0 < N → x ^ N = -(l : Om l) → F ≤ IntermediateField.adjoin ℚ_[l] {x} → Module.finrank ℚ_[l] F * (minpoly F x).natDegree ≤ N := by sorry
