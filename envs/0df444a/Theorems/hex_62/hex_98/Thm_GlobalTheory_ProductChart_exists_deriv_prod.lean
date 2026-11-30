-- Prove2me | Theorems.hex_62.hex_98.Thm_GlobalTheory_ProductChart_exists_deriv_prod
-- name    : GlobalTheory.ProductChart.exists_deriv_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:11:22.752748+00:00
-- url     : https://prove2.me/theorems/629888dc-8d09-57a9-8971-72de350cc8fc
-- title:
--   Product Chart: exists deriv prod
-- statement:
--   The Product Chart construction uses the exists deriv prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L108-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L108-L166

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem GlobalTheory.ProductChart.exists_deriv_prod {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℝ} (hs : 0 ≤ s)
    (x : X) (m : ℕ) (E : Fin m → A) (φ : Fin m → X →L[ℝ] ℝ) (hE : ∀ i, ‖E i‖ ≤ 1)
    (hφ : ∀ i, |φ i x| ≤ s) :
    ∃ (L : X →L[ℝ] A) (B : A),
      B * (List.ofFn fun i => NormedSpace.exp (φ i x • E i)).prod = 1 ∧
      ‖B - 1‖ ≤ Real.exp (m * s) - 1 ∧
      ‖(List.ofFn fun i => NormedSpace.exp (φ i x • E i)).prod - 1‖ ≤ Real.exp (m * s) - 1 ∧
      HasStrictFDerivAt (fun y => (List.ofFn fun i => NormedSpace.exp (φ i y • E i)).prod) L x ∧
      ∀ v, ‖B * L v - ∑ i, φ i v • E i‖ ≤ (Real.exp (2 * m * s) - 1) * ∑ i, |φ i v| := by sorry
