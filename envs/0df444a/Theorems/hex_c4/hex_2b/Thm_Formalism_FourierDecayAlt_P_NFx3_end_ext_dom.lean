-- Prove2me | Theorems.hex_c4.hex_2b.Thm_Formalism_FourierDecayAlt_P_NFx3_end_ext_dom
-- name    : Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:14.97882+00:00
-- url     : https://prove2.me/theorems/c42b4087-51d4-5385-bb4d-c61e5cb17675
-- title:
--   NFx3: end ext dom
-- statement:
--   The NFx3 construction uses the end ext dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L255-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L255-L262

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx3.end_ext_dom {A B : Module.End ℂ (RadSp k r z z' π π')}
    (h : ∀ Φ : RadSp k r z z' π π', ∀ c ∈ OmX r, ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
      ((A Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g = (B Φ : Fn k r (Wq →L[ℂ] Wp)) c g) : A = B := by sorry
