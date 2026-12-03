-- Prove2me | Theorems.hex_a1.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_actual_zeta_smooth
-- name    : Formalism.FourierDecayAlt.P.NFx4.actual_zeta_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:48:39.667201+00:00
-- url     : https://prove2.me/theorems/a1c9d9b4-2007-56ad-9283-af1ab14bfd99
-- title:
--   NFx4: actual zeta smooth
-- statement:
--   The NFx4 construction uses the actual zeta smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L849-L868
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L849-L868

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx4.actual_zeta_smooth (X : ActualOps k r z z' π π') {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {w : ℂ | Tz k r z * Tz k r z' < Complex.normSq w})
    {W W₁ W₂ : Module.End ℂ (RadSp k r z z' π π')} (hW : IsMulZ W f) (hW₁ : IsMulZ W₁ (dZ f))
    (hW₂ : IsMulZ W₂ (dZb f)) (Y : ℂ) :
    X.t Y 1 0 * W = W * X.t Y 1 0 - W₁ * X.t Y 1 1 ∧ X.t Y 1 1 * W = W * X.t Y 1 1 ∧
      X.t Y 0 1 * W = W * X.t Y 0 1 + W₂ * X.t Y 1 1 := by sorry
