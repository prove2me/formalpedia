-- Prove2me | Theorems.hex_81.hex_51.Thm_P2M_Formalism_FourierDecayAlt_P5_HerA_aeval_mem__face2a8fe8bf
-- name    : P2M_Formalism_FourierDecayAlt_P5_HerA_aeval_mem__face2a8fe8bf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:34.488588+00:00
-- url     : https://prove2.me/theorems/8151a3fe-79f0-5861-93c0-6de55b06d5c7
-- title:
--   P2 M Formalism Fourier Decay Alt P5 Her A aeval mem  face2a8fe8bf: P2 M Formalism Fourier Decay Alt P5 Her A aeval mem  face2a8fe8bf
-- statement:
--   The P2 M Formalism Fourier Decay Alt P5 Her A aeval mem  face2a8fe8bf construction uses the P2 M Formalism Fourier Decay Alt P5 Her A aeval mem  face2a8fe8bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InvMemOfKappa.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InvMemOfKappa.lean#L20-L26

import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_c0.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SignedCoordinateEqSignSmul
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_8f.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMemOfKappa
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A T : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype T]

theorem P2M_Formalism_FourierDecayAlt_P5_HerA_aeval_mem__face2a8fe8bf (𝒜 : StarSubalgebra ℂ A) {x : A} (hx : x ∈ 𝒜) (p : Polynomial ℂ) :
    Polynomial.aeval x p ∈ 𝒜 := by sorry

alias «Formalism».«FourierDecayAlt».«P5».«HerA».«aeval_mem'» := P2M_Formalism_FourierDecayAlt_P5_HerA_aeval_mem__face2a8fe8bf
