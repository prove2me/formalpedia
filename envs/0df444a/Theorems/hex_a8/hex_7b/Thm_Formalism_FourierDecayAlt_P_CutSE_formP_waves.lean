-- Prove2me | Theorems.hex_a8.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutSE_formP_waves
-- name    : Formalism.FourierDecayAlt.P.CutSE.formP_waves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:45:17.882866+00:00
-- url     : https://prove2.me/theorems/a87b36ca-228b-5e9d-9048-530f741b76cc
-- title:
--   Cut SE: form P waves
-- statement:
--   The Cut SE construction uses the form P waves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L101-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L101-L128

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

theorem Formalism.FourierDecayAlt.P.CutSE.formP_waves (l : Fin r) (i : Fin (r + 1)) {W W1 W2 W' : Module.End ℂ (RadSp k r z z' π π')} {s s1 s2 : ℂ}
    (hW : multiplicationOperator W (fun c _ => fsv s (c l))) (h1 : multiplicationOperator W1 (fun c _ => fsv s1 (c l)))
    (h2 : multiplicationOperator W2 (fun c _ => fsv s2 (c l))) (h' : multiplicationOperator W' (fun c _ => fsv (s + s1 - s2) (c l)))
    (Φ Ψ : RadSp k r z z' π π') : LocFacts₂ μ i (W (W1 Φ)) (W2 Ψ) c = LocFacts₂ μ i (W' Φ) Ψ c := by sorry
