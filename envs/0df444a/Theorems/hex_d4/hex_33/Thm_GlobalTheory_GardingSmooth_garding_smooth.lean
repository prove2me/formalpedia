-- Prove2me | Theorems.hex_d4.hex_33.Thm_GlobalTheory_GardingSmooth_garding_smooth
-- name    : GlobalTheory.GardingSmooth.garding_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:41:04.937131+00:00
-- url     : https://prove2.me/theorems/d433cb1b-f622-5b9c-9676-68bb980349f2
-- title:
--   Garding Smooth: garding smooth
-- statement:
--   The Garding Smooth construction uses the garding smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContDiffExtension.lean#L185-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContDiffExtension.lean#L185-L285

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_7c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff Topology Manifold
noncomputable section
open GlobalTheory GlobalTheory.GardingSmooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.GardingSmooth.garding_smooth : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ →
    ∀ β : Matrix (Fin n) (Fin n) ℂ → ℂ, SmoothOnG ε β → HasCompactSupport (fun g : UJ ε => β (umat g)) →
    ∀ u : H, SmoothOnGV ε (fun g => σ g (∫ y : UJ ε, β (umat y) • σ (umat y) u ∂(muG ε))) := by sorry
