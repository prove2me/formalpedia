-- Prove2me | Theorems.hex_d8.hex_a7.Thm_GlobalTheory_RealPeriodCocycle_exists_coboundary
-- name    : GlobalTheory.RealPeriodCocycle.exists_coboundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:06.097206+00:00
-- url     : https://prove2.me/theorems/d8a74e48-78e6-570e-992e-9cefd9cbf7f8
-- title:
--   Real Period Cocycle: exists coboundary
-- statement:
--   The Real Period Cocycle construction uses the exists coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L287-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L287-L319

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {U : Set E}

theorem GlobalTheory.RealPeriodCocycle.exists_coboundary (hU : IsOpen U) (a : Fin g → Pt E g → ℂ)
    (ha : ∀ k, DifferentiableOn ℂ (a k) (cov U g))
    (hc : ∀ k j, ∀ P ∈ cov U g,
      a k (P.1, P.2 + Pi.single j 1) + a j P = a j (P.1, P.2 + Pi.single k 1) + a k P) :
    ∃ ψ : Pt E g → ℂ, DifferentiableOn ℂ ψ (cov U g) ∧
      ∀ k, ∀ P ∈ cov U g, ψ (P.1, P.2 + Pi.single k 1) = ψ P + a k P := by sorry
