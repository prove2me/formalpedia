-- Prove2me | Theorems.hex_83.hex_a5.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_dSpan
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.star_dSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:47.309653+00:00
-- url     : https://prove2.me/theorems/83a5d2ed-c539-55e5-a2cf-c13162fc9cdc
-- title:
--   M2: star d Span
-- statement:
--   The M2 construction uses the star d Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L364-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L364-L384

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.TLA.M2.star_dSpan {L : LevelData A r} {st : Start A} (hL : IsStarLevel L) (h : IsLevelStart L st)
    {X0 M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X0 (kapL L) (tz L)) :
    star M ∈ dSpan st (star X0) (io (L.ζ * L.ζbi * L.GGi)) (io (L.TT • L.ζi)) := by sorry
