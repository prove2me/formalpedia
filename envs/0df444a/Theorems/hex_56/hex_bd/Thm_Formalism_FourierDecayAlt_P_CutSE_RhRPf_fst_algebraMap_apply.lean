-- Prove2me | Theorems.hex_56.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutSE_RhRPf_fst_algebraMap_apply
-- name    : Formalism.FourierDecayAlt.P.CutSE.RhRPf.fst_algebraMap_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:10:58.88048+00:00
-- url     : https://prove2.me/theorems/56bdf184-7ae0-5b1b-90a9-8fb9252f71be
-- title:
--   Rh RPf: fst algebra Map apply
-- statement:
--   The Rh RPf construction uses the fst algebra Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhR.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhR.lean#L26-L26

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_61.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.P.CutSE.RhRPf
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.CutSE.RhRPf.fst_algebraMap_apply (w : ℂ) (v : V) : (algebraMap ℂ (Pr V) w).1 v = w • v := by sorry
