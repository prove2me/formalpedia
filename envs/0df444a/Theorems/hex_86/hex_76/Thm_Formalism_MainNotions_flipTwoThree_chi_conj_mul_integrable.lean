-- Prove2me | Theorems.hex_86.hex_76.Thm_Formalism_MainNotions_flipTwoThree_chi_conj_mul_integrable
-- name    : Formalism.MainNotions.flipTwoThree.chi_conj_mul_integrable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:35.306131+00:00
-- url     : https://prove2.me/theorems/8676cff3-1fe0-58f9-ba65-5414b0cc6f6d
-- title:
--   flip Two Three: chi conj mul integrable
-- statement:
--   The flip Two Three construction uses the chi conj mul integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2743-L2747
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2743-L2747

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

theorem Formalism.MainNotions.flipTwoThree.chi_conj_mul_integrable (e e' : ι →₀ ℕ) :
    Integrable (fun θ => (starRingEnd ℂ) (chi e θ) * chi e' θ) (muT ι) := by sorry
