-- Prove2me | Theorems.hex_4c.hex_12.Thm_Formalism_FourierDecayAlt_P_NFx4_t_mulZ
-- name    : Formalism.FourierDecayAlt.P.NFx4.t_mulZ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:04:20.120018+00:00
-- url     : https://prove2.me/theorems/4c122049-b8df-5bcc-a7fe-937be95860b0
-- title:
--   NFx4: t mul Z
-- statement:
--   The NFx4 construction uses the t mul Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L842-L847
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L842-L847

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

theorem Formalism.FourierDecayAlt.P.NFx4.t_mulZ (X : ActualOps k r z z' π π') {W : Module.End ℂ (RadSp k r z z' π π')} {f : ℂ → ℂ} (hW : IsMulZ W f)
    (Y : ℂ) (a b : Fin 2) (Φ : RadSp k r z z' π π') {x : (Fin r → ℂ) × Mx k r} (hx : x ∈ DomR k r z z') :
    (X.t Y a b (W Φ) : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 =
      tL k r z z' (Fin.last r) Y a b
        (fun y => f (zetaL k r z z' (Fin.last r) y) • (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 y) x.2 := by sorry
