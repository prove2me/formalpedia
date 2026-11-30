-- Prove2me | Theorems.hex_a3.hex_f7.Thm_P2M_GroundTheory_Automorphic_GodementJacquet_exists_bound_kernel__ae260dec74d4
-- name    : P2M_GroundTheory_Automorphic_GodementJacquet_exists_bound_kernel__ae260dec74d4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:04.278807+00:00
-- url     : https://prove2.me/theorems/a3f72a47-b916-5f1b-a1a7-9f13b64a7763
-- title:
--   P2 M Ground Theory Automorphic Godement Jacquet exists bound kernel  ae260dec74d4: P2 M Ground Theory Automorphic Godement Jacquet exists bound kernel  ae260dec74d4
-- statement:
--   The P2 M Ground Theory Automorphic Godement Jacquet exists bound kernel  ae260dec74d4 construction uses the P2 M Ground Theory Automorphic Godement Jacquet exists bound kernel  ae260dec74d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L263-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L263-L304

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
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
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem P2M_GroundTheory_Automorphic_GodementJacquet_exists_bound_kernel__ae260dec74d4 {Φ Ψ' : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ)
    (hΨ' : IsSchwartzBruhat Ψ') (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ y : GL (Fin m) F,
      ∫⁻ X, ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψ' X‖ₑ ∂matrixMeasure (n := Fin m) μ₁ ≤
        B * ENNReal.ofReal (min 1 (((LocalField.residueCard F : ℝ) ^ m) ^ ordDet y)) := by sorry

alias «GroundTheory».«Automorphic».«GodementJacquet».«exists_bound_kernel₂» := P2M_GroundTheory_Automorphic_GodementJacquet_exists_bound_kernel__ae260dec74d4
