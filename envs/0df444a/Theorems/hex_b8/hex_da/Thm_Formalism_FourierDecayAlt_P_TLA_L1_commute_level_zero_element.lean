-- Prove2me | Theorems.hex_b8.hex_da.Thm_Formalism_FourierDecayAlt_P_TLA_L1_commute_level_zero_element
-- name    : Formalism.FourierDecayAlt.P.TLA.L1.commute_level_zero_element
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:55.35756+00:00
-- url     : https://prove2.me/theorems/b8daf746-fb5d-59da-a29e-c1943c859b0c
-- title:
--   L1: commute level zero element
-- statement:
--   The L1 construction uses the commute level zero element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L109-L115

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_c2.hex_9e.Thm_Formalism_FourierDecayAlt_P_Fr9_commute_level_zero_element

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.L1.commute_level_zero_element {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) (Y : ℂ) {M : SlopeTestRemainingChoices S A} (hM : kMat st M) :
    Commute M (io (L.l0 Y)) := by sorry
