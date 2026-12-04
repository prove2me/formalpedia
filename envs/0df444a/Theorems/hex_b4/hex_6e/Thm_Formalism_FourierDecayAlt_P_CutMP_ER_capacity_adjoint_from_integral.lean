-- Prove2me | Theorems.hex_b4.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capacity_adjoint_from_integral
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.capacity_adjoint_from_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:48.754164+00:00
-- url     : https://prove2.me/theorems/b46eac89-0aeb-5777-8408-1f4ca8b89125
-- title:
--   ER: capacity adjoint from integral
-- statement:
--   The ER construction uses the capacity adjoint from integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjFrom.lean#L183-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjFrom.lean#L183-L220

import Definitions.hex_e2.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjCut
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Definitions.hex_cf.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERHaarPos
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_46.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialAdjointOfParts
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.ER.capacity_adjoint_from_integral : CapAdjFromInt := by sorry
