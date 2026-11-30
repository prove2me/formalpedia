-- Prove2me | Theorems.hex_74.hex_62.Thm_GlobalTheory_HomCovolume_det_ne_zero_of_detNorm
-- name    : GlobalTheory.HomCovolume.det_ne_zero_of_detNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:45:10.40844+00:00
-- url     : https://prove2.me/theorems/7462c9c3-f91d-53ab-830f-9f5e212ab1c5
-- title:
--   Hom Covolume: det ne zero of det Norm
-- statement:
--   The Hom Covolume construction uses the det ne zero of det Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L515-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L515-L521

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HomCovolume.det_ne_zero_of_detNorm {j : ℕ} {g : MatInf E j} (hg : 0 < detNorm E j g) (w : InfinitePlace E) :
    (Matrix.of (g w)).det ≠ 0 := by sorry
