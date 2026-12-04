-- Prove2me | Theorems.hex_55.hex_73.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_norm_wl_le__2b778b06d501
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_norm_wl_le__2b778b06d501
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:35.184174+00:00
-- url     : https://prove2.me/theorems/5573f771-a1e6-51c4-9685-5974a25697b8
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE norm wl le  2b778b06d501: P2 M Formalism Fourier Decay Alt P Cut SE norm wl le  2b778b06d501
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE norm wl le  2b778b06d501 construction uses the P2 M Formalism Fourier Decay Alt P Cut SE norm wl le  2b778b06d501 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L195-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEPairAtDeriv.lean#L195-L205

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_norm_wl_le__2b778b06d501 (A B : ℂ) : ‖wl A B‖ ≤ ‖A‖ + ‖B‖ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«norm_wl_le'» := P2M_Formalism_FourierDecayAlt_P_CutSE_norm_wl_le__2b778b06d501
