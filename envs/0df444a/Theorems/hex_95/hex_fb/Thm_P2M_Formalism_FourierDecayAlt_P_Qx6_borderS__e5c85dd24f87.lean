-- Prove2me | Theorems.hex_95.hex_fb.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_borderS__e5c85dd24f87
-- name    : P2M_Formalism_FourierDecayAlt_P_Qx6_borderS__e5c85dd24f87
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:24.912588+00:00
-- url     : https://prove2.me/theorems/95fb07e8-cff3-58d2-afc1-7f60562eb40f
-- title:
--   P2 M Formalism Fourier Decay Alt P Qx6 border S  e5c85dd24f87: P2 M Formalism Fourier Decay Alt P Qx6 border S  e5c85dd24f87
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Qx6 border S  e5c85dd24f87 construction uses the P2 M Formalism Fourier Decay Alt P Qx6 border S  e5c85dd24f87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L345-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L345-L349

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

theorem P2M_Formalism_FourierDecayAlt_P_Qx6_borderS__e5c85dd24f87 (hB : BorderS) (hE : GlRel E) (hv : IsBorder e es v) (u : ℂ) :
    qminor E (bS v es) (bS v es) u = Tm E (u - (m : ℂ)) es es * qminor E v v u -
        ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
          (E es (v x) * qminor E (v ∘ skip1 w) (v ∘ skip1 x) u * E (v w) es) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Qx6».«borderS'» := P2M_Formalism_FourierDecayAlt_P_Qx6_borderS__e5c85dd24f87
