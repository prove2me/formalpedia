-- Prove2me | Theorems.hex_99.hex_7f.Thm_Formalism_IndefR_SchurOrthogonalityAlt_dKer_contDiff
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.dKer_contDiff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:25.12405+00:00
-- url     : https://prove2.me/theorems/997fd959-5f53-5819-83a6-145519778ef8
-- title:
--   Schur Orthogonality Alt: d Ker cont Diff
-- statement:
--   The Schur Orthogonality Alt construction uses the d Ker cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L114-L117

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.dKer_contDiff {Z : Matrix (Fin n) (Fin n) ℂ} {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (dKer Z Φ) := by sorry
