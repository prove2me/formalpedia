-- Prove2me | Theorems.hex_57.hex_64.Thm_GlobalTheory_SgInfDD_smooth_dsigW
-- name    : GlobalTheory.SgInfDD.smooth_dsigW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:17:48.951076+00:00
-- url     : https://prove2.me/theorems/57649f90-0c96-55ac-bd44-8585da240f49
-- title:
--   Sg Inf DD: smooth dsig W
-- statement:
--   The Sg Inf DD construction uses the smooth dsig W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothVectorsDenseInvariant.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothVectorsDenseInvariant.lean#L92-L99

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInfDD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)}

theorem GlobalTheory.SgInfDD.smooth_dsigW (hσ : IsURepOn (GG k r) σ) {v : H} (hv : IsSmoothVec (k := k) (r := r) σ v) :
    ∀ Ys : List (Mat k r), (∀ Y ∈ Ys, InLieHpk k r Y) → IsSmoothVec (k := k) (r := r) σ (dsigW σ Ys v) := by sorry
