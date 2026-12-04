-- Prove2me | Theorems.hex_5c.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBF_mat_cons
-- name    : Formalism.FourierDecayAlt.P.PBF.mat_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:56:10.562361+00:00
-- url     : https://prove2.me/theorems/5ccbff1a-d64c-5e27-9a91-b7bbc5330891
-- title:
--   PBF: mat cons
-- statement:
--   The PBF construction uses the mat cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L434-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L434-L437

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBF.mat_cons (QQ : ℂ → M2 (Q.Pr V)) (y : ℂ) (L W : List (Letter ℂ (Fin n))) :
    JL ((⟨true, 0, y⟩ : Letter ℂ (Fin (n + 1))) :: L.map upL) * RRw QQ (W.map upL) =
      ins (0 : Fin (n + 1)) (YangianSpanCharacter.T.J (SlopeTestRemainingChoices (Fin (n + 1)) (Q.Pr V))) * liftM (JL L * RRw QQ W) := by sorry
