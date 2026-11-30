-- Prove2me | Theorems.hex_b2.hex_45.Thm_GlobalTheory_ProductChart_continuous_chart
-- name    : GlobalTheory.ProductChart.continuous_chart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:11:23.502792+00:00
-- url     : https://prove2.me/theorems/b2457c58-9d5d-5b5b-b666-0b8fa047ecac
-- title:
--   Product Chart: continuous chart
-- statement:
--   The Product Chart construction uses the continuous chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L407-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L407-L415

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
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.ProductChart.continuous_chart {N : ℕ} {E : Fin N → Matrix (Fin n) (Fin n) ℂ}
    (Θ : EuclideanSpace ℝ (Fin N) → UJ ε)
    (hΘ : ∀ y, uMat (Θ y) = (List.ofFn fun i => NormedSpace.exp (y i • E i)).prod) :
    Continuous Θ := by sorry
