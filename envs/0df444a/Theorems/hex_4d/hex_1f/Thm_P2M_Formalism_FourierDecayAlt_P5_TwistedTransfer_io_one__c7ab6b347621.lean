-- Prove2me | Theorems.hex_4d.hex_1f.Thm_P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_one__c7ab6b347621
-- name    : P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_one__c7ab6b347621
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:32:43.22714+00:00
-- url     : https://prove2.me/theorems/4d1feb25-0389-4987-a6e2-5b9358a79440
-- title:
--   P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io one  c7ab6b347621: P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io one  c7ab6b347621
-- statement:
--   The P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io one  c7ab6b347621 construction uses the P2 M Formalism Fourier Decay Alt P5 Twisted Transfer io one  c7ab6b347621 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteMatrixTwoEntries.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteMatrixTwoEntries.lean#L33-L34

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

theorem P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_one__c7ab6b347621 : (io (1 : A) : SlopeTestRemainingChoices S A) = 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P5».«TwistedTransfer».«io_one'» := P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_one__c7ab6b347621
