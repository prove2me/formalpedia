-- Prove2me | Theorems.hex_d7.hex_c9.Thm_Formalism_MainNotions_flipTwoThree_ranks_facts
-- name    : Formalism.MainNotions.flipTwoThree.ranks_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:26:09.942144+00:00
-- url     : https://prove2.me/theorems/d7c91826-6c74-444a-8ed1-2306ea3ca00b
-- title:
--   flip Two Three: ranks facts
-- statement:
--   The flip Two Three construction uses the ranks facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2285-L2301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2285-L2301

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

theorem Formalism.MainNotions.flipTwoThree.ranks_facts (D : D7) (i : ℕ) (hi : i < D.R.m) :
    1 ≤ D.R.N i ∧ 1 ≤ D.R.N (i + 1) ∧ D.R.N i ≤ D.R.N (i + 1) ∧ D.R.N (i + 1) ≤ D.R.N D.R.m ∧ 1 ≤ D.R.m ∧
      1 ≤ D.R.f ∧ D.R.f ≤ D.R.N D.R.m ∧ D.R.N D.R.m ≤ D.R.m * D.R.N (i + 1) := by sorry
