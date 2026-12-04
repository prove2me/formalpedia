-- Prove2me | Theorems.hex_b4.hex_c0.Thm_P2M_Formalism_FourierDecayAlt_P_PBO_integrable_decay3__346a887ba30a
-- name    : P2M_Formalism_FourierDecayAlt_P_PBO_integrable_decay3__346a887ba30a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:26.452181+00:00
-- url     : https://prove2.me/theorems/b4c0c390-1b3c-576d-ae01-dca8dcf09e8a
-- title:
--   P2 M Formalism Fourier Decay Alt P PBO integrable decay3  346a887ba30a: P2 M Formalism Fourier Decay Alt P PBO integrable decay3  346a887ba30a
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBO integrable decay3  346a887ba30a construction uses the P2 M Formalism Fourier Decay Alt P PBO integrable decay3  346a887ba30a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralNormLeDecay.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralNormLeDecay.lean#L38-L45

import Definitions.hex_18.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XiBound
import Definitions.hex_59.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLeIntegralFsv
import Definitions.hex_71.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralNormLeDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem P2M_Formalism_FourierDecayAlt_P_PBO_integrable_decay3__346a887ba30a : Integrable (fun s : ℂ => ((1 + ‖s‖) ^ 3)⁻¹) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBO».«integrable_decay3'» := P2M_Formalism_FourierDecayAlt_P_PBO_integrable_decay3__346a887ba30a
