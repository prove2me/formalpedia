-- Prove2me | Theorems.hex_54.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_nuLift_le
-- name    : Formalism.MainNotions.flipTwoThree.nuLift_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:38.674617+00:00
-- url     : https://prove2.me/theorems/54a5f4e6-7bbe-5ce9-94a3-809e888a77e6
-- title:
--   flip Two Three: nu Lift le
-- statement:
--   The flip Two Three construction uses the nu Lift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2142-L2189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2142-L2189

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

theorem Formalism.MainNotions.flipTwoThree.nuLift_le {D : D7} {u : D.what₂.Word} {Cn x b L b' Sc eta : ℝ}
    (hN : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) (hW : Wts D u Cn x b b' Sc eta)
    (τ : D.what₂.Tau) (i : ℕ) (hi : i < D.R.m) (a : Fin (D.R.N i)) :
    (nuLift D u τ i a : ℝ) ≤ (3 + Cn) * (x * b) := by sorry
