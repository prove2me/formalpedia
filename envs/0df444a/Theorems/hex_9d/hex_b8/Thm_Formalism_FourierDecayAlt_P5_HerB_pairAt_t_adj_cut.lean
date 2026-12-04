-- Prove2me | Theorems.hex_9d.hex_b8.Thm_Formalism_FourierDecayAlt_P5_HerB_pairAt_t_adj_cut
-- name    : Formalism.FourierDecayAlt.P5.HerB.pairAt_t_adj_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:03:36.642254+00:00
-- url     : https://prove2.me/theorems/9db8b0d5-aa4a-5748-8724-338a9e23961c
-- title:
--   Her B: pair At t adj cut
-- statement:
--   The Her B construction uses the pair At t adj cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairAtTAdjCut.lean#L73-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairAtTAdjCut.lean#L73-L178

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P5.HerB.pairAt_t_adj_cut (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (hP : IsPlace P z z' π π') (X : ActualOps P.k P.r z z' π π')
    (μ : Measure (Mt P.k P.r)) (hμ : B.IsHaarOn (Glev P.k P.r (Fin.last P.r)) μ)
    (Φ Ψ : RadSp P.k P.r z z' π π') (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r) (ε : ℝ) (hε : 0 < ε)
    (hΦ0 : ∀ g ∈ Glev P.k P.r (Fin.last P.r), GGl P.k P.r z z' g < ε → (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0)
    (hΨ0 : ∀ g ∈ Glev P.k P.r (Fin.last P.r), GGl P.k P.r z z' g < ε → (Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0)
    (Y : ℂ) (a b : Fin 2) (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : Integrable (fun x : Mt P.k P.r => B.hsInner ((X.t Y a b Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h2 : Integrable (fun x : Mt P.k P.r => B.hsInner ((Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((X.t (star Y) b a Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h3 : Integrable (fun x : Mt P.k P.r => B.hsInner ((X.t Y 1 1 Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h4 : Integrable (fun x : Mt P.k P.r => B.hsInner ((Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((X.t (star Y) 1 1 Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ) :
    pairAt μ (X.t Y a b Φ) Ψ c = pairAt μ Φ (X.t (star Y) b a Ψ) c := by sorry
