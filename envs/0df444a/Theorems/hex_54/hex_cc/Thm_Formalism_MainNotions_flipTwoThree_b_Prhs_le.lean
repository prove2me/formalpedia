-- Prove2me | Theorems.hex_54.hex_cc.Thm_Formalism_MainNotions_flipTwoThree_b_Prhs_le
-- name    : Formalism.MainNotions.flipTwoThree.b_Prhs_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:22:52.201134+00:00
-- url     : https://prove2.me/theorems/54cc1cda-d16e-5acf-935f-2b90ac54d0b8
-- title:
--   flip Two Three: b Prhs le
-- statement:
--   The flip Two Three construction uses the b Prhs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L911-L962
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L911-L962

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

theorem Formalism.MainNotions.flipTwoThree.b_Prhs_le {D : D7} {u : D.what₂.Word} {Cn x b L b' Sc eta : ℝ} (CP : ℝ)
    (hn : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) :
    Prhs D u CP L b' Sc eta ≤ -(∑ t ∈ tops D, aT D u t * Real.log (Tu D u)) +
      |CP| * (4 * Cn + 5) * (D.R.f * D.R.m * D.R.N D.R.m * b' * L) := by sorry
