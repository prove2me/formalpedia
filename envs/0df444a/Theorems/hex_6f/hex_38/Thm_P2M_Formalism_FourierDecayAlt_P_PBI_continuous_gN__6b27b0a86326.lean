-- Prove2me | Theorems.hex_6f.hex_38.Thm_P2M_Formalism_FourierDecayAlt_P_PBI_continuous_gN__6b27b0a86326
-- name    : P2M_Formalism_FourierDecayAlt_P_PBI_continuous_gN__6b27b0a86326
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:44.12356+00:00
-- url     : https://prove2.me/theorems/6f38c1d2-28c5-5650-9846-2471b5e95583
-- title:
--   P2 M Formalism Fourier Decay Alt P PBI continuous g N  6b27b0a86326: P2 M Formalism Fourier Decay Alt P PBI continuous g N  6b27b0a86326
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBI continuous g N  6b27b0a86326 construction uses the P2 M Formalism Fourier Decay Alt P PBI continuous g N  6b27b0a86326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCoefficientHasCompactSupport.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCoefficientHasCompactSupport.lean#L153-L156

import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt.P.PBI.Sm
variable {k j ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem P2M_Formalism_FourierDecayAlt_P_PBI_continuous_gN__6b27b0a86326 : Continuous (fun g : B.Mat k (j + ρ) => B.gN g) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBI».«continuous_gN'» := P2M_Formalism_FourierDecayAlt_P_PBI_continuous_gN__6b27b0a86326
