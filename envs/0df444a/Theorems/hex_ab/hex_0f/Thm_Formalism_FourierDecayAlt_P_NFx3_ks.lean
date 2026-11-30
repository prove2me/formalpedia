-- Prove2me | Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
-- name    : Formalism.FourierDecayAlt.P.NFx3.ks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:55.052782+00:00
-- url     : https://prove2.me/theorems/ab0fa546-5982-49df-938a-c711dd09f1c1
-- title:
--   NFx3: ks
-- statement:
--   The NFx3 construction uses the ks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L299-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L299-L323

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
variable (Xo : ActualOps k r z z' π π')

theorem Formalism.FourierDecayAlt.P.NFx3.ks (Y0 : ℂ) {ι : Type*} [Fintype ι] (x : ι → ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (dec : ι → Mx k r → (Wq →L[ℂ] Wp))
    (hsm : ∀ σ, SmoothLev k r (Fin.last r) (Qx5.Dp k r z z') (dec σ))
    (hev : ∀ σ, ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
      tL k r z z' (Fin.last r) Y0 1 1 (dec σ) g = ((GGl k r z z' g : ℂ) * x σ) • dec σ g) (p : ℂ[X]) :
    ∀ (Ψ : RadSp k r z z' π π') (a : ι → ℂ),
      (∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z', (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = ∑ σ, a σ • dec σ g) →
      ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
        ((aeval (Xo.fn 5 * Xo.t Y0 1 1) p Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
          ∑ σ, (p.eval (x σ) * a σ) • dec σ g := by sorry
