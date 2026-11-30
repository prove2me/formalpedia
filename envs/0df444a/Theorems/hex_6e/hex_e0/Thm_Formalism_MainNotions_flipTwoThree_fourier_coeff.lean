-- Prove2me | Theorems.hex_6e.hex_e0.Thm_Formalism_MainNotions_flipTwoThree_fourier_coeff
-- name    : Formalism.MainNotions.flipTwoThree.fourier_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:39.176132+00:00
-- url     : https://prove2.me/theorems/6ee0aaff-d141-5c03-9bc6-270cf1adb7c4
-- title:
--   flip Two Three: fourier coeff
-- statement:
--   The flip Two Three construction uses the fourier coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2749-L2767
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2749-L2767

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
open MeasureTheory Complex
variable {ι : Type} [Fintype ι]

theorem Formalism.MainNotions.flipTwoThree.fourier_coeff (b : (ι →₀ ℕ) → ℂ) (hb : Summable fun e => ‖b e‖) (e : ι →₀ ℕ) :
    ∫ θ, (starRingEnd ℂ) (chi e θ) * ∑' e', b e' * chi e' θ ∂(muT ι) = b e := by sorry
