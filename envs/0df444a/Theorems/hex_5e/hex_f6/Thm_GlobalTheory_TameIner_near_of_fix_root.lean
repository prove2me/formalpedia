-- Prove2me | Theorems.hex_5e.hex_f6.Thm_GlobalTheory_TameIner_near_of_fix_root
-- name    : GlobalTheory.TameIner.near_of_fix_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:50.69941+00:00
-- url     : https://prove2.me/theorems/5ef6bd1f-94a8-50c3-93b3-5c868ee318c1
-- title:
--   Tame Iner: near of fix root
-- statement:
--   The Tame Iner construction uses the near of fix root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameInertiaCharactersPowersOfOmega.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameInertiaCharactersPowersOfOmega.lean#L35-L36

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemInertiaQlIffResidueTrivialStatement
import Definitions.hex_4b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalRootOfUnityMulKummerRootMinpolyStatement
import Definitions.hex_7e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisFixingMaxUnramifiedMapConjStatement
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharOpenKerTrivialFixingNormalStatement
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowFixingNormalOfNearStatement
import Definitions.hex_ef.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixingKummerRootMovesLessStatement
import Definitions.hex_a1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmega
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
noncomputable section
open GlobalTheory GlobalTheory.TameIner

theorem GlobalTheory.TameIner.near_of_fix_root : ∀ (l : ℕ) [Fact l.Prime] (F : FinExt l), ∃ M : ℕ, 0 < M ∧ ¬ l ∣ M ∧ ∀ ρ : Om l, ρ ^ M = -(l : Om l) → ∀ g : GQ l, (∀ y : Om l, ‖y‖ ≤ 1 → ‖g y - y‖ < 1) → g ρ = ρ → ∀ x ∈ F.1, x ≠ 0 → ‖g x - x‖ < ‖x‖ := by sorry
