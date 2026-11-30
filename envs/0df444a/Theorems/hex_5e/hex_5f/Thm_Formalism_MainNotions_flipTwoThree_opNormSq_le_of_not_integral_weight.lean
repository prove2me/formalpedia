-- Prove2me | Theorems.hex_5e.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_opNormSq_le_of_not_integral_weight
-- name    : Formalism.MainNotions.flipTwoThree.opNormSq_le_of_not_integral_weight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:28:26.428083+00:00
-- url     : https://prove2.me/theorems/5e5f374f-2849-4eef-9c8f-4968a08f750c
-- title:
--   flip Two Three: op Norm Sq le of not integral weight
-- statement:
--   The flip Two Three construction uses the op Norm Sq le of not integral weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2247-L2270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2247-L2270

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
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.opNormSq_le_of_not_integral_weight (D : D7) (u : D.what₂.Word) (X : KerData D u) (hCM : X.ConjMetric) (hG : AdmittedGaloisConjugateKernels X)
    (i : ℕ) (hi : i < D.R.m) (hK : (D.fm u).KRat i) (s : D.what₂.LL →+* ℂ)
    (hn : ¬ ∃ n : D.what₂.Tau → ℕ, ∀ τ, ((n τ : ℕ) : ℚ) = absQ (nuLift D u τ i)) (c : ℝ) (hc : 0 ≤ c) :
    opSq D ((D.fm u).lat i) ((D.fm u).lat (i + 1)) s ((D.fm u).KL i hK) ≤ c := by sorry
