-- Prove2me | Theorems.hex_95.hex_7f.Thm_GlobalTheory_LocalPositionData_position_data_exist
-- name    : GlobalTheory.LocalPositionData.position_data_exist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:13.628346+00:00
-- url     : https://prove2.me/theorems/957f1e37-6c9a-5d06-a260-91324c5338b2
-- title:
--   Local Position Data: position data exist
-- statement:
--   The Local Position Data construction uses the position data exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalSlotDataOffExceptionalPrimes.lean#L21-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocalSlotDataOffExceptionalPrimes.lean#L21-L116

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_6b.hex_15.Def_Formalism_PadicSubsetSums_StableGradedCounts_TOPSgLe
import Definitions.hex_75.hex_d3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TOPSgRange
import Definitions.hex_7d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ShiftedJumpUpperBoundLeTwistBoundStatement
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSlotConditionsAtLetterStatement
import Definitions.hex_00.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimeThresholdNumericsAlongFamilyStatement
import Definitions.hex_72.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowJumpsAndCloudInWindowsAlongFamilyStatement
import Definitions.hex_1b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParametersBaseSizeBoundsAlongFamilyStatement
import Definitions.hex_48.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorPrimesLtSpecialPrimeThresholdEventuallyStatement
import Definitions.hex_8c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalSlotDataOffExceptionalPrimes
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.LocalPositionData

theorem GlobalTheory.LocalPositionData.position_data_exist : ∀ {eps : ℝ} (Fm : FamP eps), ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (a : Fm.Ix x), AdmissibleParameterJ.JumpConditions (Fm.L x a) → ∀ l : ℕ, l.Prime → LevelStarExponents.lStar (Fm.L x a) < (l : ℝ) → (5 ≤ l ∧ (Fm.D x a).R.t + 1 < l ∧ l ≠ (Fm.D x a).host.q ∧ l ≠ (Fm.D x a).host.d ∧ l ∉ (Fm.D x a).host.small) ∧ (l ∉ GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes.Exc (Fm.L x a) → ∀ j : ℕ, 1 ≤ j → j ≤ (Fm.D x a).R.m → ∀ (n : ℕ) [NeZero n] (up : ZMod n → Bool) (τ : ZMod n → (Fm.D x a).what₂.Tau), ∃ (h w η : ZMod n → ℕ) (typ : ZMod n → Bool) (U : ZMod n → Multiset ℤ), tableLineDegreeTwo.PositionHyps l n (Fm.D x a).R.t h w η typ U ∧ ∀ (c : ZMod n) (b : ℤ), ((U c).count (b + w c) = 1 ↔ (b : ℚ) ∈ AdmissibleParameterJ.JW (Fm.D x a) (up c) j (τ c)) ∧ (U c).count (b + w c) ≤ 1) := by sorry
