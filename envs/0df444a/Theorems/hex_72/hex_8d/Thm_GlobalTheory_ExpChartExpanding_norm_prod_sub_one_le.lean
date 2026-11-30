-- Prove2me | Theorems.hex_72.hex_8d.Thm_GlobalTheory_ExpChartExpanding_norm_prod_sub_one_le
-- name    : GlobalTheory.ExpChartExpanding.norm_prod_sub_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:10:38.511052+00:00
-- url     : https://prove2.me/theorems/728d9b98-4bad-5c51-92b5-c4abdddeaef3
-- title:
--   Exp Chart Expanding: norm prod sub one le
-- statement:
--   The Exp Chart Expanding construction uses the norm prod sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L70-L87

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem GlobalTheory.ExpChartExpanding.norm_prod_sub_one_le {s : ℝ} : ∀ (m : ℕ) (E : Fin m → A) (t : Fin m → ℝ),
    (∀ i, ‖E i‖ ≤ 1) → (∀ i, t i ∈ Set.Icc 0 s) →
    ‖(List.ofFn fun i => NormedSpace.exp (t i • E i)).prod - 1‖ ≤ Real.exp (m * s) - 1
  := by sorry
