-- Prove2me | Theorems.hex_a5.hex_94.Thm_Formalism_FourierDecayAlt_P_CutSE_OpX_opAt_aeval
-- name    : Formalism.FourierDecayAlt.P.CutSE.OpX.opAt_aeval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:10:27.766278+00:00
-- url     : https://prove2.me/theorems/a59440b3-d8da-5dde-8ac9-d33c0ee54653
-- title:
--   Op X: op At aeval
-- statement:
--   The Op X construction uses the op At aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpX.lean#L84-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpX.lean#L84-L113

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_a8.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffIteratedFDerivBounded
import Definitions.hex_59.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsVecApply
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Definitions.hex_d7.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorFrame
import Definitions.hex_5f.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorEquivariance
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.P.CutSE.OpX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.AdmissibleLieWords PI.UnitaryCorollaryDerivatives.CRH
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.OpX.opAt_aeval {x : (Fin r → ℂ) × Mx k r} {a : Pr (RadSp k r z z' π π')}
    {M : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)} (h : OpAt x a.1 M) (p : Polynomial ℂ) :
    OpAt x (Polynomial.aeval a p).1 (Polynomial.aeval M p) := by sorry
