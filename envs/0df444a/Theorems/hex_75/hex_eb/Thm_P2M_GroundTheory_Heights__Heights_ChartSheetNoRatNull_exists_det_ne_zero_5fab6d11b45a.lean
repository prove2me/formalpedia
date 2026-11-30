-- Prove2me | Theorems.hex_75.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_det_ne_zero_5fab6d11b45a
-- name    : P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_det_ne_zero_5fab6d11b45a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:04.823507+00:00
-- url     : https://prove2.me/theorems/75eb3e96-3331-597e-92d0-17ae95364d19
-- title:
--   P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists det ne zero 5fab6d11b45a: P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists det ne zero 5fab6d11b45a
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists det ne zero 5fab6d11b45a construction uses the P2 M Ground Theory Heights  Heights Chart Sheet No Rat Null exists det ne zero 5fab6d11b45a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L83-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSheetNoRatNull.lean#L83-L101

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
import Theorems.hex_9d.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_det_ne_zero_9afc28185559

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_det_ne_zero_5fab6d11b45a {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {p : Fin d → MvPolynomial (Fin n) ℂ} {q : MvPolynomial (Fin n) ℂ}
    (hfin : ∀ y, (RatChart.ratFibre J p q y).Finite) {U : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ}
    (hsd : DifferentiableOn ℂ s U) (hsec : ∀ y ∈ U, A *ᵥ s y = y ∧ s y ∈ zeroSet J)
    {W₀ : Set (Fin d → ℂ)} (hW₀ : IsOpen W₀) (hW₀D : W₀ ⊆ U ∩ s ⁻¹' {x | eval x q ≠ 0})
    (hne : W₀.Nonempty) :
    ∃ w ∈ W₀, (ReciprocityTheory.AnForm.A.jacC (fun w => RatChart.ratMap p q (s w)) w).det ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartSheetNoRatNull».«exists_det_ne_zero» := P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_det_ne_zero_5fab6d11b45a
