-- Prove2me | Theorems.hex_9b.hex_42.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_dH_continuousAt
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.dH_continuousAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:55:09.56152+00:00
-- url     : https://prove2.me/theorems/9b424589-7a89-56f3-8fbf-ce7df4c46ce3
-- title:
--   Last Block Continuity: d H continuous At
-- statement:
--   The Last Block Continuity construction uses the d H continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L213-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L213-L221

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.dH_continuousAt (P : M.Par) (l0 : ℕ) (TT : ℝ) (w : List C.Letter) (h : C.LPt) (m : ℕ)
    (e : Wd.Ix (Fin w.length)) (ρ : M.Ty P) (c0 : ℂ) (hG : D.ptG TT P.r (h ++ [(m, c0)]) ≠ 0) :
    ContinuousAt (fun c : ℂ => Top.dH P l0 TT w (h ++ [(m, c)]) e ρ) c0 := by sorry
