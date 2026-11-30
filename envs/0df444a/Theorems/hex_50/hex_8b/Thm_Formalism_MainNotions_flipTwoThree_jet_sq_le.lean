-- Prove2me | Theorems.hex_50.hex_8b.Thm_Formalism_MainNotions_flipTwoThree_jet_sq_le
-- name    : Formalism.MainNotions.flipTwoThree.jet_sq_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:40.683163+00:00
-- url     : https://prove2.me/theorems/508b474a-c0f5-5f7a-a8b5-75cf62565a2f
-- title:
--   flip Two Three: jet sq le
-- statement:
--   The flip Two Three construction uses the jet sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1919-L1939
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1919-L1939

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.jet_sq_le {σ : Type} (cf : (σ →₀ ℕ) → ℂ) (Q : MvPolynomial σ ℂ) :
    ‖jet cf Q‖ ^ 2 ≤ fockSq Q * ∑ e ∈ Q.support, (e.prod fun _ n => (n.factorial : ℝ)) * ‖cf e‖ ^ 2 := by sorry
