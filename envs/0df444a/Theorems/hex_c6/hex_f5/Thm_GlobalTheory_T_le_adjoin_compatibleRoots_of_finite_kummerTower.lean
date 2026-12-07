-- Prove2me | Theorems.hex_c6.hex_f5.Thm_GlobalTheory_T_le_adjoin_compatibleRoots_of_finite_kummerTower
-- name    : GlobalTheory.T.le_adjoin_compatibleRoots_of_finite_kummerTower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:41.73226+00:00
-- url     : https://prove2.me/theorems/c6f5f39e-d314-57fb-a313-35f0c0b6c96a
-- title:
--   T: le adjoin compatible Roots of finite kummer Tower
-- statement:
--   The T construction uses the le adjoin compatible Roots of finite kummer Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LeAdjoinCompatibleRootsOfFiniteKummerTowerStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LeAdjoinCompatibleRootsOfFiniteKummerTowerStatement.lean#L11-L12

import Mathlib
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeAdjoinCompatibleRootsOfFiniteKummerTower
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeAdjoinCompatibleRootsOfFiniteKummerTowerStatement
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

theorem GlobalTheory.T.le_adjoin_compatibleRoots_of_finite_kummerTower : ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (ϖ : PiSys l e) (F : IntermediateField ℚ_[l] (Om l)), FiniteDimensional ℚ_[l] F → F ≤ ϖ.Kinf → ∃ n : ℕ, F ≤ IntermediateField.adjoin ℚ_[l] {ϖ.seq n ^ e} := by sorry
