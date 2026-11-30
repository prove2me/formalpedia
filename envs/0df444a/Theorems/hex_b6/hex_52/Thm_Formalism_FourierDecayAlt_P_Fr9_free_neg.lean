-- Prove2me | Theorems.hex_b6.hex_52.Thm_Formalism_FourierDecayAlt_P_Fr9_free_neg
-- name    : Formalism.FourierDecayAlt.P.Fr9.free_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:04:15.899254+00:00
-- url     : https://prove2.me/theorems/b65299da-1d2e-482b-a60a-971fb765c4be
-- title:
--   Fr9: free neg
-- statement:
--   The Fr9 construction uses the free neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L191-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L191-L192

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_9f.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteLevelZeroElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr9
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
  {r : ℕ}
variable {b : S}

theorem Formalism.FourierDecayAlt.P.Fr9.free_neg {x : SlopeTestRemainingChoices S A} (hx : FreeOf b x) : FreeOf b (-x) := by sorry
