-- Prove2me | Theorems.hex_a7.hex_69.Thm_GlobalTheory_Hk_PsiExc_contour
-- name    : GlobalTheory.Hk.PsiExc.contour
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:25.329131+00:00
-- url     : https://prove2.me/theorems/a76942ae-2c78-511f-b2e1-9439f06e35d0
-- title:
--   Psi Exc: contour
-- statement:
--   The Psi Exc construction uses the contour property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZero.lean#L181-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZero.lean#L181-L355

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.PsiExc

theorem GlobalTheory.Hk.PsiExc.contour (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) (Z : Finset ℝ) (c₀ C u T d : ℝ) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1 / 20) (hC : 0 < C) (hZ : 𝓕.ExcZ χ c₀ Z) (hu : 2 ≤ u) (hT : 1 ≤ T)
    (hd : d = c₀ / (8 * 𝓕.ell T))
    (hb : ∀ s : ℂ, 1 - c₀ / 2 / 𝓕.ell s.im ≤ s.re → s.re ≤ 3 → (∀ β ∈ Z, s ≠ (β : ℂ)) →
      ‖deriv (𝓕.F χ) s / 𝓕.F χ s - ∑ β ∈ Z, 1 / (s - (β : ℂ))‖ ≤ C * 𝓕.ell s.im ^ 2) :
    ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        LSeries (𝓕.lamChi χ) (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) *
          (u : ℂ) ^ (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) /
          (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I))
      - (if χ = 1 then (u : ℂ) else 0) + ∑ β ∈ Z, (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤
      18 * ((C * 𝓕.ell T ^ 2 + 2 / d) * u / T) + 4 * (T * (C * 𝓕.ell T ^ 2 + 2 / d) * u ^ (1 - 2 * d))
        + 2 * u ^ (1 - 2 * d) := by sorry
