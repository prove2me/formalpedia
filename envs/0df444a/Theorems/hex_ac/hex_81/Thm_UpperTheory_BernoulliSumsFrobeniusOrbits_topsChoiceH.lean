-- Prove2me | Theorems.hex_ac.hex_81.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsChoiceH
-- name    : UpperTheory.BernoulliSumsFrobeniusOrbits.topsChoiceH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:26:32.281038+00:00
-- url     : https://prove2.me/theorems/ac81c03b-9c9f-5887-924f-30a58cac9e16
-- title:
--   Bernoulli Sums Frobenius Orbits: tops Choice H
-- statement:
--   The Bernoulli Sums Frobenius Orbits construction uses the tops Choice H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean#L30-L67

import Definitions.hex_33.hex_ea.Def_Development_AutomorphicArithmetic_ThickFrames_MarkedLow
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_0c.hex_c3.Def_Development_AutomorphicArithmetic_ThickFrames_topsBase
import Definitions.hex_14.hex_5a.Def_Development_AutomorphicArithmetic_ThickFrames_topsChoiceH
import Theorems.hex_5c.hex_9d.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.BernoulliSumsFrobeniusOrbits Formalism.G0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX

theorem UpperTheory.BernoulliSumsFrobeniusOrbits.topsChoiceH :
    ∀ eps C8 : ℝ, 0 < eps → eps < 1 / 52 → ∃ Cb x0 : ℝ, 0 < Cb ∧ ∀ (s : Scale) (R : Ranks) (H : Host R), s.eps = eps → x0 ≤ s.x →
      RankVal s R → HostConst s C8 H → (∃ Y : ℝ, PairWin s Y ∧ PairRow Y s.eps H) →
      ∃ TT : Finset R.A, s.delta1 * R.n / 2 ≤ (TT.card : ℝ) ∧ (TT.card : ℝ) ≤ 2 * s.delta1 * R.n ∧
        BadOK s Cb { H with TT := TT } ∧ R.toFrame.Shares TT (s.x ^ (-1 + eps)) := by sorry
