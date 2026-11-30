-- Prove2me | Theorems.hex_4b.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr6_fnC
-- name    : Formalism.FourierDecayAlt.P.Fr6.fnC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:33:36.350054+00:00
-- url     : https://prove2.me/theorems/4b3784f2-7e24-4446-a148-2b1c53bf49e9
-- title:
--   Fr6: fn C
-- statement:
--   The Fr6 construction uses the fn C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L398-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L398-L410

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.Fr6.fnC (L : LevelData A r) {y : SlopeTestRemainingChoices S A} (h : ∀ g ∈ zfns L, Commute y (io g)) :
    y * kapL L = kapL L * y ∧ y * io (L.ζb * L.GGi) = io (L.ζb * L.GGi) * y ∧
      y * (io L.ζbi * io L.GG) = io L.ζbi * io L.GG * y ∧ y * tz L = tz L * y := by sorry
