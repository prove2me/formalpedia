-- Prove2me | Theorems.hex_58.hex_60.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_borderE__0b56facfa6e2
-- name    : P2M_Formalism_FourierDecayAlt_P_Qx6_borderE__0b56facfa6e2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:41.015202+00:00
-- url     : https://prove2.me/theorems/5860edd8-ff68-5b31-a6d2-457250d35c4b
-- title:
--   P2 M Formalism Fourier Decay Alt P Qx6 border E  0b56facfa6e2: P2 M Formalism Fourier Decay Alt P Qx6 border E  0b56facfa6e2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Qx6 border E  0b56facfa6e2 construction uses the P2 M Formalism Fourier Decay Alt P Qx6 border E  0b56facfa6e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L339-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L339-L343

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} {E : Fin n → Fin n → A} {e es : Fin n} {v : Fin m → Fin n}

theorem P2M_Formalism_FourierDecayAlt_P_Qx6_borderE__0b56facfa6e2 (hB : BorderE) (hE : GlRel E) (hv : IsBorder e es v) (u : ℂ) :
    qminor E (bE e v) (bE e v) u = qminor E v v (u - 1) * Tm E u e e -
        ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
          (E (v w) e * qminor E (v ∘ skip1 w) (v ∘ skip1 x) (u - 2) * E e (v x)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Qx6».«borderE'» := P2M_Formalism_FourierDecayAlt_P_Qx6_borderE__0b56facfa6e2
