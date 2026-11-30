-- Prove2me | Theorems.hex_cb.hex_a8.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_hasDerivAt
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.expS_hasDerivAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:45:39.080054+00:00
-- url     : https://prove2.me/theorems/cba8bc0c-be0e-4ed5-b802-b1b66326298c
-- title:
--   Schur Orthogonality Alt: exp S has Deriv At
-- statement:
--   The Schur Orthogonality Alt construction uses the exp S has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L65-L74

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.expS_hasDerivAt (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Z)) (NormedSpace.exp (t • Z) * Z) t := by sorry
