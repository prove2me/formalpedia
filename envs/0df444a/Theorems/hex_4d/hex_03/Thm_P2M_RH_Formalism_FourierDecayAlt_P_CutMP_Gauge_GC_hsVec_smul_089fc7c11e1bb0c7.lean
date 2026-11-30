-- Prove2me | Theorems.hex_4d.hex_03.Thm_P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7
-- name    : P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:24:40.402223+00:00
-- url     : https://prove2.me/theorems/4d038586-e0f0-4c8c-9e5d-43efb1e58729
-- title:
--   P2 M RH Formalism Fourier Decay Alt P Cut MP Gauge GC hs Vec smul 089fc7c11e1bb0c7: P2 M RH Formalism Fourier Decay Alt P Cut MP Gauge GC hs Vec smul 089fc7c11e1bb0c7
-- statement:
--   The P2 M RH Formalism Fourier Decay Alt P Cut MP Gauge GC hs Vec smul 089fc7c11e1bb0c7 construction uses the P2 M RH Formalism Fourier Decay Alt P Cut MP Gauge GC hs Vec smul 089fc7c11e1bb0c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTKLineCut.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTKLineCut.lean#L113-L117

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7 (c : ℂ) (A : Wq →L[ℂ] Wp) : B.hsVec (c • A) = c • B.hsVec A := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«hsVec_smul» := P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7
