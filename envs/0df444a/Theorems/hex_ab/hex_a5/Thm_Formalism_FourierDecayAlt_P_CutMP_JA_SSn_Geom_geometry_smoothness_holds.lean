-- Prove2me | Theorems.hex_ab.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_geometry_smoothness_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_smoothness_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:47:16.0069+00:00
-- url     : https://prove2.me/theorems/aba5ce39-dd96-5f30-81c7-ea94ed066b9d
-- title:
--   Geom: geometry smoothness holds
-- statement:
--   The Geom construction uses the geometry smoothness holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothHermitianRankTwo.lean#L56-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothHermitianRankTwo.lean#L56-L104

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_93.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Definitions.hex_f1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothHermitianRankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open S1

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_smoothness_holds : GeomSmooth := by sorry
