-- Prove2me | Theorems.hex_c4.hex_75.Thm_GlobalTheory_CellBump_uInt_self_zero
-- name    : GlobalTheory.CellBump.uInt_self_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:47.20148+00:00
-- url     : https://prove2.me/theorems/c475afc2-a3b9-5a41-a233-a39b689de716
-- title:
--   Cell Bump: u Int self zero
-- statement:
--   The Cell Bump construction uses the u Int self zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCellPartUnfoldedIntegralPositive.lean#L115-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCellPartUnfoldedIntegralPositive.lean#L115-L130

import Mathlib
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_68.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRankinSelbergSchurTermFinsuppEulerProductStatement
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_a7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowCongruenceDetWeightMeasurableInvariant
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArchTranslatedSqrtWeightedFunGoodMirabolicTop
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
import Definitions.hex_69.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCellPartUnfoldedIntegralPositive
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal ComplexConjugate nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CellBump
open GlobalTheory.CellDec GlobalTheory.RSJ
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}

theorem GlobalTheory.CellBump.uInt_self_zero {Φ : (Fin (m + 1) → Cinf E) → ℂ} (hΦ : ∀ u, 0 ≤ (Φ u).re ∧ (Φ u).im = 0)
    (φ : GA E (m + 1) → ℂ) (N : ℕ) (g : GA E (m + 1)) :
    GlobalTheory.ZEul.uInt φ φ Φ N 0 g = ((GlobalTheory.ZEul.uInt φ φ Φ N 0 g).re : ℂ) ∧ 0 ≤ (GlobalTheory.ZEul.uInt φ φ Φ N 0 g).re := by sorry
