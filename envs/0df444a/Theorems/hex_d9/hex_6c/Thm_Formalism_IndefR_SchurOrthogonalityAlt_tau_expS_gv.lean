-- Prove2me | Theorems.hex_d9.hex_6c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_tau_expS_gv
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.tau_expS_gv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:19:34.306421+00:00
-- url     : https://prove2.me/theorems/d96c1ba7-246f-5f0d-a8de-a253f6c21358
-- title:
--   Schur Orthogonality Alt: tau exp S gv
-- statement:
--   The Schur Orthogonality Alt construction uses the tau exp S gv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L99-L109

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem Formalism.IndefR.SchurOrthogonalityAlt.tau_expS_gv {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (t : ℝ) (x : H) :
    τ (NormedSpace.exp (t • Z)) (gv ε τ Φ x) =
      ∫ h, Φ (NormedSpace.exp (t • -Z) * umat h) • τ (umat h) x ∂(muG ε) := by sorry
