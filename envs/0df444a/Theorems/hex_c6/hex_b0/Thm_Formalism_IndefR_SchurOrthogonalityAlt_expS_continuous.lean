-- Prove2me | Theorems.hex_c6.hex_b0.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_continuous
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.expS_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:46.243338+00:00
-- url     : https://prove2.me/theorems/c6b0cf51-b0ee-5c48-a38e-0fbb7bc72689
-- title:
--   Schur Orthogonality Alt: exp S continuous
-- statement:
--   The Schur Orthogonality Alt construction uses the exp S continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L76-L78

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.expS_continuous (Z : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun u : ℝ => NormedSpace.exp (u • Z)) := by sorry
