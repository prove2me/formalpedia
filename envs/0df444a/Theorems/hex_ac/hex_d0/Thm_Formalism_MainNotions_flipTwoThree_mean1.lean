-- Prove2me | Theorems.hex_ac.hex_d0.Thm_Formalism_MainNotions_flipTwoThree_mean1
-- name    : Formalism.MainNotions.flipTwoThree.mean1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:35.575083+00:00
-- url     : https://prove2.me/theorems/acd051f1-7705-51f0-bb88-6cfe98e2eb8d
-- title:
--   flip Two Three: mean1
-- statement:
--   The flip Two Three construction uses the mean1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2964-L2973
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2964-L2973

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex

theorem Formalism.MainNotions.flipTwoThree.mean1 (g : ℂ → ℂ) (hg : Differentiable ℂ g) : ∫ θ : ℝ, g (cexp ((θ : ℂ) * I)) ∂mu1 = g 0 := by sorry
