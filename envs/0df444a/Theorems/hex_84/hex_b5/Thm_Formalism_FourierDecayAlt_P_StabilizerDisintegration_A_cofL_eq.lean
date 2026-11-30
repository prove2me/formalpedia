-- Prove2me | Theorems.hex_84.hex_b5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_cofL_eq
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.cofL_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:00:34.365288+00:00
-- url     : https://prove2.me/theorems/84b5b37d-6ee9-513b-a417-aa7d0cd5c455
-- title:
--   A: cof L eq
-- statement:
--   The A construction uses the cof L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L254-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L254-L264

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_b9.hex_f3.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cofL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.cofL_eq (S : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r) :
    D.cofL S γ = Fz k r S.z *ᵥ star (Pi.single (Fin.last r) 1 ᵥ* (Zhat k r S.z S.z' γ).adjugate) := by sorry
