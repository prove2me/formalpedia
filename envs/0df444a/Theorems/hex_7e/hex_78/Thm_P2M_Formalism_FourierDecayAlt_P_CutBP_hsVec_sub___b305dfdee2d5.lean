-- Prove2me | Theorems.hex_7e.hex_78.Thm_P2M_Formalism_FourierDecayAlt_P_CutBP_hsVec_sub___b305dfdee2d5
-- name    : P2M_Formalism_FourierDecayAlt_P_CutBP_hsVec_sub___b305dfdee2d5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:45:07.501845+00:00
-- url     : https://prove2.me/theorems/7e7882f9-ab23-59bc-abe9-26e9643d6aef
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut BP hs Vec sub   b305dfdee2d5: P2 M Formalism Fourier Decay Alt P Cut BP hs Vec sub   b305dfdee2d5
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut BP hs Vec sub   b305dfdee2d5 construction uses the P2 M Formalism Fourier Decay Alt P Cut BP hs Vec sub   b305dfdee2d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L30-L33

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutBP_hsVec_sub___b305dfdee2d5 (A C : Wq →L[ℂ] Wp) : B.hsVec (A - C) = B.hsVec A - B.hsVec C := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutBP».«hsVec_sub''» := P2M_Formalism_FourierDecayAlt_P_CutBP_hsVec_sub___b305dfdee2d5
