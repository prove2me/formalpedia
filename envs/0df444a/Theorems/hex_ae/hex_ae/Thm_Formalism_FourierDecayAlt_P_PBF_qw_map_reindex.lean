-- Prove2me | Theorems.hex_ae.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBF_qw_map_reindex
-- name    : Formalism.FourierDecayAlt.P.PBF.qw_map_reindex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:06:40.321057+00:00
-- url     : https://prove2.me/theorems/aeaeb235-c823-47f7-98d0-13ac46dce17d
-- title:
--   PBF: qw map reindex
-- statement:
--   The PBF construction uses the qw map reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L579-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L579-L583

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.PBF.qw_map_reindex {S S' : Type} (q : ℂ → ℂ) (f : S → S') (u : List (Letter ℂ S)) (Y : ℂ) :
    qw q (u.map fun l => (⟨l.plus, f l.intersection_update_fsHerm_neg_one, l.pt⟩ : Letter ℂ S')) Y = qw q u Y := by sorry
