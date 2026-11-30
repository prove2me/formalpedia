-- Prove2me | Theorems.hex_88.hex_2d.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_lintegral_zeta_lt_top
-- name    : GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.lintegral_zeta_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:22:19.83891+00:00
-- url     : https://prove2.me/theorems/882ddc0d-bd68-5368-983a-68fe159d34bf
-- title:
--   Is Central Coeff: lintegral zeta lt top
-- statement:
--   The Is Central Coeff construction uses the lintegral zeta lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L291-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L291-L346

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

theorem GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.lintegral_zeta_lt_top (hc : IsCentralCoeff m α c)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1) :
    ∫⁻ g, ‖Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s * c g‖ₑ ∂μ < ∞ := by sorry
