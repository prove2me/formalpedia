-- Prove2me | Theorems.hex_8a.hex_4b.Thm_P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_right__8b639d1dba11
-- name    : P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_right__8b639d1dba11
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:47:34.328995+00:00
-- url     : https://prove2.me/theorems/8a4ba0d5-a931-547a-8b68-c07617360adc
-- title:
--   P2 M Formalism Fourier Decay Alt P PBO hs Inner zero right  8b639d1dba11: P2 M Formalism Fourier Decay Alt P PBO hs Inner zero right  8b639d1dba11
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBO hs Inner zero right  8b639d1dba11 construction uses the P2 M Formalism Fourier Decay Alt P PBO hs Inner zero right  8b639d1dba11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L56-L61

import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_right__8b639d1dba11 {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (A : Wq →L[ℂ] Wp) : B.hsInner A (0 : Wq →L[ℂ] Wp) = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBO».«hsInner_zero_right'» := P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_right__8b639d1dba11
