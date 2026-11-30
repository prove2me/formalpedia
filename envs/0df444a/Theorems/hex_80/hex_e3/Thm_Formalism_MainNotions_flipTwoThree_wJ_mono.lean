-- Prove2me | Theorems.hex_80.hex_e3.Thm_Formalism_MainNotions_flipTwoThree_wJ_mono
-- name    : Formalism.MainNotions.flipTwoThree.wJ_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:06:45.44811+00:00
-- url     : https://prove2.me/theorems/80e34dc9-d50a-5b72-8a15-d7a0ef5ed0bb
-- title:
--   flip Two Three: w J mono
-- statement:
--   The flip Two Three construction uses the w J mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2137-L2140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2137-L2140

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

theorem Formalism.MainNotions.flipTwoThree.wJ_mono {D : D7} {u : D.what₂.Word} {Cn x b b' Sc eta : ℝ} (hW : Wts D u Cn x b b' Sc eta)
    (τ : D.what₂.Tau) : ∀ j, j < D.R.m → wJ D u τ 0 ≤ wJ D u τ j
  := by sorry
