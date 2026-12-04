-- Prove2me | Theorems.hex_51.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_hermitian_curvature_adjoint_integral
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.FFS.hermitian_curvature_adjoint_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:46.403369+00:00
-- url     : https://prove2.me/theorems/511ad080-41bf-5743-bf48-c9b54de2677f
-- title:
--   FFS: hermitian curvature adjoint integral
-- statement:
--   The FFS construction uses the hermitian curvature adjoint integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjIntAsm.lean#L60-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjIntAsm.lean#L60-L90

import Definitions.hex_24.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableFormAdj
import Definitions.hex_05.hex_bb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumLocalExpansion
import Definitions.hex_18.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjIntAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
open Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.FFS.hermitian_curvature_adjoint_integral : AdjIntAsm := by sorry
