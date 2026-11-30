-- Prove2me | Theorems.hex_73.hex_9f.Thm_P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_sub__71ab1c38c97f
-- name    : P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_sub__71ab1c38c97f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:57:16.871053+00:00
-- url     : https://prove2.me/theorems/739fd7d8-b648-5bda-8740-92cc64854910
-- title:
--   P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io sub  71ab1c38c97f: P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io sub  71ab1c38c97f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io sub  71ab1c38c97f construction uses the P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io sub  71ab1c38c97f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteMatrixTwoEntries.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteMatrixTwoEntries.lean#L27-L28

import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_27.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteMatrixTwoEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Fintype S] [DecidableEq S]

theorem P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_sub__71ab1c38c97f (x y : A) : (io (x - y) : SlopeTestRemainingChoices S A) = io x - io y := by sorry

alias «Formalism».«FourierDecayAlt».«P5».«TwistedTransfer».«io_sub'» := P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_sub__71ab1c38c97f
