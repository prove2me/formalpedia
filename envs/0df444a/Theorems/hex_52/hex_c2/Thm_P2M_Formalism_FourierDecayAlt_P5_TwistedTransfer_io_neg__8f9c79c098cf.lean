-- Prove2me | Theorems.hex_52.hex_c2.Thm_P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_neg__8f9c79c098cf
-- name    : P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_neg__8f9c79c098cf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:34.476045+00:00
-- url     : https://prove2.me/theorems/52c2233e-b2eb-5f91-987c-eb47ffff5b19
-- title:
--   P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io neg  8f9c79c098cf: P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io neg  8f9c79c098cf
-- statement:
--   The P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io neg  8f9c79c098cf construction uses the P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io neg  8f9c79c098cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteMatrixTwoEntries.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteMatrixTwoEntries.lean#L30-L31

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

theorem P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_neg__8f9c79c098cf (x : A) : (io (-x) : SlopeTestRemainingChoices S A) = -io x := by sorry

alias «Formalism».«FourierDecayAlt».«P5».«TwistedTransfer».«io_neg'» := P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_neg__8f9c79c098cf
