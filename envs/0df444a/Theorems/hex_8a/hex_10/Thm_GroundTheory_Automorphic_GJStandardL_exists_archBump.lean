-- Prove2me | Theorems.hex_8a.hex_10.Thm_GroundTheory_Automorphic_GJStandardL_exists_archBump
-- name    : GroundTheory.Automorphic.GJStandardL.exists_archBump
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:38.534938+00:00
-- url     : https://prove2.me/theorems/8a10e0f7-15bf-5f11-8a7b-17f112b0150a
-- title:
--   GJStandard L: exists arch Bump
-- statement:
--   The GJStandard L construction uses the exists arch Bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L201-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L201-L351

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.exists_archBump (μ : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μ.IsHaarMeasure]
    {f : AdelicGLn.InfiniteAdelicGL K n → ℂ} (hf : Continuous f) {x₀ : AdelicGLn.InfiniteAdelicGL K n}
    (h0 : f x₀ ≠ 0) :
    ∃ φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ), (∀ s, Integrable (archIntegrand φ f s) μ) ∧
      (∀ s, ∫⁻ x, ‖archIntegrand φ f s x‖ₑ ∂μ ≠ 0) ∧ Differentiable ℂ (archZeta μ φ f) ∧
      ∃ s, archZeta μ φ f s ≠ 0 := by sorry
