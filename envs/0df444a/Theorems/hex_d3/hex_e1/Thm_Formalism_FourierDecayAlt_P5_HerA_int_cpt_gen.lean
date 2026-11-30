-- Prove2me | Theorems.hex_d3.hex_e1.Thm_Formalism_FourierDecayAlt_P5_HerA_int_cpt_gen
-- name    : Formalism.FourierDecayAlt.P5.HerA.int_cpt_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:06:09.555205+00:00
-- url     : https://prove2.me/theorems/d3e1a32b-5fdc-535d-852d-11913bc42c5f
-- title:
--   Her A: int cpt gen
-- statement:
--   The Her A construction uses the int cpt gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CsliceContinuous.lean#L22-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CsliceContinuous.lean#L22-L90

import Definitions.hex_0a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCpt
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_6c.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CsliceContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P5.HerA.int_cpt_gen (μ : Measure (Mt k r)) (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ)
    (Φ Θ : RadSp k r z z' π π') (c : Fin r → ℂ) (v : Wq) (K : Set (Mx k r)) (hKc : IsCompact K)
    (hKG : K ⊆ {g | 0 < GGl k r z z' g}) (hc : c ∈ OmX r)
    (f : Mt k r → ℂ) (hf : (f = fun x => ⟪(Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v,
        (Θ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v⟫_ℂ) ∨
      (f = fun x => ⟪(Θ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v,
        (Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v⟫_ℂ))
    (hΦ0 : ∀ g ∈ Glev k r (Fin.last r), g ∉ K → (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0) :
    Integrable f μ := by sorry
