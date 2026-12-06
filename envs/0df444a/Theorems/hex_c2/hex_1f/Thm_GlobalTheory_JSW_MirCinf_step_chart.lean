-- Prove2me | Theorems.hex_c2.hex_1f.Thm_GlobalTheory_JSW_MirCinf_step_chart
-- name    : GlobalTheory.JSW.MirCinf.step_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:55.131669+00:00
-- url     : https://prove2.me/theorems/c21f779a-82d2-51f7-9168-135c23271c39
-- title:
--   Mir Cinf: step chart
-- statement:
--   The Mir Cinf construction uses the step chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovArchimedeanTotallyComplexMirabolic.lean#L85-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovArchimedeanTotallyComplexMirabolic.lean#L85-L177

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_15.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharacters
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCompactPartitionOnCompact
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSectionStatement
import Definitions.hex_dd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslateStatement
import Definitions.hex_33.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSumStatement
import Definitions.hex_88.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnipotentTimesGLrSetClosedSubgroupStatement
import Definitions.hex_e0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTruncatedRowUnipotentInvariantNonzeroStatement
import Definitions.hex_bd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReductionStatement
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegrStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanMatrixSmoothingNeZeroAtOneStatement
import Definitions.hex_df.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovArchimedeanTotallyComplexMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.step_chart (ρ : Fin n) (hρ : (ρ : ℕ) + 1 < n) {lam : (GL (Fin n) (Cinf E) → ℂ) → ℂ}
    (ih : LevRepInf E n ρ lam) {α : (Fin n → Fin n → Cinf E) → ℂ}
    (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ {x | IsUnit (Matrix.of x)})
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {B : Y × (Fin n → Fin n → Cinf E) → ℂ}
    (hB : ContDiffOn ℝ ∞ B {p | IsUnit (Matrix.of p.2)}) (hBe : ∀ y, IsWhitInf fun g => B (y, matInf g))
    {C : Set (GL (Fin n) (Cinf E))} (hC : IsCompact C)
    (hBC : ∀ y, ∀ g ∈ levSetInf E n (ρ + 1), B (y, matInf g) ≠ 0 →
      ∃ u ∈ GlobalTheory.SmGL.unipB (Cinf E) (Fin n), u⁻¹ * g ∈ C)
    {j : InfinitePlace E → Fin n} (hj : ∀ w, j w ≤ ρ) {φ : Y × (Fin n → Cinf E) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ {z | ∀ w, z.2 (j w) w ≠ 0}) :
    ∃ T : (GL (Fin n) (Cinf E) → ℂ) → Y → GL (Fin n) (Cinf E) → ℂ, IsKerOpInf T ∧
      ∀ W, IsModGrowthInf W → IsWhitInf W → ∀ y, ∀ g ∈ levSetInf E n (ρ + 1),
        T W y g = φ (y, rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E))) * B (y, matInf g) *
          lam (smoothMatInf α W) := by sorry
