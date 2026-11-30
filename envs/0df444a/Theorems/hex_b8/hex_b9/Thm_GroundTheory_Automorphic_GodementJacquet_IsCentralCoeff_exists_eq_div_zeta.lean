-- Prove2me | Theorems.hex_b8.hex_b9.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_exists_eq_div_zeta
-- name    : GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.exists_eq_div_zeta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:22:35.605196+00:00
-- url     : https://prove2.me/theorems/b8b975df-7737-5a0d-b8b8-badf3f96d964
-- title:
--   Is Central Coeff: exists eq div zeta
-- statement:
--   The Is Central Coeff construction uses the exists eq div zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L375-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L375-L482

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] [NeZero m] {α : ℂ}
  {c : GL (Fin m) F → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.exists_eq_div_zeta (hc : IsCentralCoeff m α c)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) :
    ∃ (Pn : ℂ[X]) (N : ℕ), ∀ s : ℂ, ‖α * qs F s ^ m‖ < 1 →
      ∫ g, Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s * c g ∂μ =
        Pn.eval (qs F s) / (qs F s ^ N * (1 - α * qs F s ^ m)) := by sorry
