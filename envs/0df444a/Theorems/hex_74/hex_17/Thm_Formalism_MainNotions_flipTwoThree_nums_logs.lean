-- Prove2me | Theorems.hex_74.hex_17.Thm_Formalism_MainNotions_flipTwoThree_nums_logs
-- name    : Formalism.MainNotions.flipTwoThree.nums_logs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:24:44.568042+00:00
-- url     : https://prove2.me/theorems/74175ac8-2ebc-4266-aa53-d599b190ec39
-- title:
--   flip Two Three: nums logs
-- statement:
--   The flip Two Three construction uses the nums logs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2116-L2135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2116-L2135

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

theorem Formalism.MainNotions.flipTwoThree.nums_logs {D : D7} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ}
    (hN : Nums D T g1 g2 Cn x b L b' Sc eta) :
    (∀ n : ℕ, 1 ≤ n → n ≤ D.R.N D.R.m → Real.log n ≤ L) ∧ Real.log D.host.v ≤ L ∧ Real.log (x * b) ≤ L ∧
      8 ≤ x * b ∧ Sc ≤ b' ∧ eta + 1 ≤ b' := by sorry
