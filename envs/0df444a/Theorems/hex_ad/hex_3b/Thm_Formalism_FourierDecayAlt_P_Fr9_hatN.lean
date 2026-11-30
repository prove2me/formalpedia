-- Prove2me | Theorems.hex_ad.hex_3b.Thm_Formalism_FourierDecayAlt_P_Fr9_hatN
-- name    : Formalism.FourierDecayAlt.P.Fr9.hatN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T13:02:37.889396+00:00
-- url     : https://prove2.me/theorems/ad3b9696-3930-4962-8330-eeddc28873b1
-- title:
--   Fr9: hat N
-- statement:
--   The Fr9 construction uses the hat N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L280-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L280-L289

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
variable {L : LevelData A r} {f : FrameData S A}

theorem Formalism.FourierDecayAlt.P.Fr9.hatN (h : IsFrame L f) {Y : ℂ} (hY : Y ∈ f.reg) (c d : ℂ) (j : Fin 2) :
    d0 f.F * (c • !![d • f.TT Y 1 j, 0; -f.TT Y 0 j, (d - 1) • f.TT Y 1 j]) =
      (c • !![d • f.hatT Y 1 j, 0; -f.hatT Y 0 j, (d - 1) • f.hatT Y 1 j]) * d0 f.F := by sorry
