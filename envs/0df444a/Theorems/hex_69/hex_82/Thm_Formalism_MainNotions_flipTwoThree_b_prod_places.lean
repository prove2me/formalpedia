-- Prove2me | Theorems.hex_69.hex_82.Thm_Formalism_MainNotions_flipTwoThree_b_prod_places
-- name    : Formalism.MainNotions.flipTwoThree.b_prod_places
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:50.800132+00:00
-- url     : https://prove2.me/theorems/6982ccd3-18e3-535d-b81e-14e3467e2dcc
-- title:
--   flip Two Three: b prod places
-- statement:
--   The flip Two Three construction uses the b prod places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L505-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L505-L537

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

theorem Formalism.MainNotions.flipTwoThree.b_prod_places {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (a : InfinitePlace K → ℝ)
    (F : (K →+* ℂ) → ℝ) (ha : ∀ v, 0 ≤ a v) (h : ∀ s, a (InfinitePlace.mk s) ≤ Real.exp (F s)) :
    ∏ v, a v ≤ Real.exp ((Formalism.HN.nPl K : ℝ) * ((∑ s, F s) / (Fintype.card (K →+* ℂ) : ℝ))) := by sorry
