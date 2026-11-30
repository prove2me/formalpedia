-- Prove2me | Theorems.hex_5e.hex_23.Thm_Formalism_MainNotions_flipTwoThree_b_absQ_nu
-- name    : Formalism.MainNotions.flipTwoThree.b_absQ_nu
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:18.123734+00:00
-- url     : https://prove2.me/theorems/5e239ce0-0045-5a22-8737-2c6edbc902fd
-- title:
--   flip Two Three: b abs Q nu
-- statement:
--   The flip Two Three construction uses the b abs Q nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L646-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L646-L654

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

theorem Formalism.MainNotions.flipTwoThree.b_absQ_nu (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m) :
    ((absQ (nuLift D u τ j) : ℚ) : ℝ) = ∑ i, ((nuN D u τ j i : ℕ) : ℝ) := by sorry
