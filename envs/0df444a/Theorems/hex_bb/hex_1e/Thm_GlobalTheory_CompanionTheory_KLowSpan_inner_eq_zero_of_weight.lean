-- Prove2me | Theorems.hex_bb.hex_1e.Thm_GlobalTheory_CompanionTheory_KLowSpan_inner_eq_zero_of_weight
-- name    : GlobalTheory.CompanionTheory.KLowSpan.inner_eq_zero_of_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T18:13:25.311867+00:00
-- url     : https://prove2.me/theorems/bb1e8108-386e-4e1c-9e1a-6d62e2529968
-- title:
--   KLow Span: inner eq zero of weight
-- statement:
--   The KLow Span construction uses the inner eq zero of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InnerEqZeroOfWeight.lean#L182-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InnerEqZeroOfWeight.lean#L182-L190

import Mathlib
import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_c5.hex_e6.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_EqSmulOfWeight
import Definitions.hex_f0.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InnerEqZeroOfWeight
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil


set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.gk.HwAlg (word word_nil word_cons)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KLowSpan
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V} {μ : Fin n → ℝ} {v : V}

theorem GlobalTheory.CompanionTheory.KLowSpan.inner_eq_zero_of_weight (hU : KUnit ε E) {ν ν' : Fin n → ℝ} {x y : V} (hx : IsWeight E ν x)
    (hy : IsWeight E ν' y) (hne : ν ≠ ν') : ⟪x, y⟫_ℂ = 0 := by sorry
