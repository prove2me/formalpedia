-- Prove2me | Theorems.hex_af.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutSE_formP_smul_right_eq_conj_mul
-- name    : Formalism.FourierDecayAlt.P.CutSE.formP_smul_right_eq_conj_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:44:06.687581+00:00
-- url     : https://prove2.me/theorems/af8ad3d1-3545-5142-9250-3def620f53f1
-- title:
--   Cut SE: form P smul right eq conj mul
-- statement:
--   The Cut SE construction uses the form P smul right eq conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L80-L87

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (c : Fin r → ℂ)

theorem Formalism.FourierDecayAlt.P.CutSE.formP_smul_right_eq_conj_mul (u v : RadSp k r z z' π π') (a : ℂ) :
    LocFacts₂ μ 0 u (a • v) c = conj a * LocFacts₂ μ 0 u v c := by sorry
