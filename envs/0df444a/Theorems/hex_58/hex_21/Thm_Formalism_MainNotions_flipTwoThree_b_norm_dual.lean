-- Prove2me | Theorems.hex_58.hex_21.Thm_Formalism_MainNotions_flipTwoThree_b_norm_dual
-- name    : Formalism.MainNotions.flipTwoThree.b_norm_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:04:34.018132+00:00
-- url     : https://prove2.me/theorems/5821534b-59dd-569e-a084-59d3911920d7
-- title:
--   flip Two Three: b norm dual
-- statement:
--   The flip Two Three construction uses the b norm dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1163-L1202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1163-L1202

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
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_norm_dual {K : Type} [Field K] [NumberField K] (β : K) (hβ : β ≠ 0)
    (htr : ∀ a : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (β * (a : K)) = (n : ℚ)) :
    1 ≤ |Algebra.norm ℚ β| * |(discr K : ℚ)| := by sorry
