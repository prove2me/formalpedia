-- Prove2me | Theorems.hex_8f.hex_9e.Thm_Formalism_FourierDecayAlt_P_PBF_act_insert_symplectic_zero
-- name    : Formalism.FourierDecayAlt.P.PBF.act_insert_symplectic_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:07:58.968704+00:00
-- url     : https://prove2.me/theorems/8f9e26fa-67e7-5232-bbd5-9f0df07ce343
-- title:
--   PBF: act insert symplectic zero
-- statement:
--   The PBF construction uses the act insert symplectic zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L400-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L400-L404

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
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

theorem Formalism.FourierDecayAlt.P.PBF.act_insert_symplectic_zero (W : Ix (Fin (n + 1)) → V) (e : Ix (Fin n)) :
    actP (ins (0 : Fin (n + 1)) (YangianSpanCharacter.T.J (SlopeTestRemainingChoices (Fin (n + 1)) (Q.Pr V)))) W (Fin.cons 0 e) = W (Fin.cons 1 e) := by sorry
