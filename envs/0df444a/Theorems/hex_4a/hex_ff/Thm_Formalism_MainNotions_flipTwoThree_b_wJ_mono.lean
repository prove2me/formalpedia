-- Prove2me | Theorems.hex_4a.hex_ff.Thm_Formalism_MainNotions_flipTwoThree_b_wJ_mono
-- name    : Formalism.MainNotions.flipTwoThree.b_wJ_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:42.341082+00:00
-- url     : https://prove2.me/theorems/4affe2a9-ed02-53ec-8e6e-e15cd96625da
-- title:
--   flip Two Three: b w J mono
-- statement:
--   The flip Two Three construction uses the b w J mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L662-L666
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L662-L666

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

theorem Formalism.MainNotions.flipTwoThree.b_wJ_mono {D : D7} {u : D.what₂.Word} {Cn x b b' Sc eta : ℝ} (hw : Wts D u Cn x b b' Sc eta) (τ : D.what₂.Tau)
    {j j' : ℕ} (hjj : j ≤ j') (hj' : j' < D.R.m) : wJ D u τ j ≤ wJ D u τ j' := by sorry
