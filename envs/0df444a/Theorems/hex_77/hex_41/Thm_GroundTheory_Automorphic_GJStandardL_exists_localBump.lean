-- Prove2me | Theorems.hex_77.hex_41.Thm_GroundTheory_Automorphic_GJStandardL_exists_localBump
-- name    : GroundTheory.Automorphic.GJStandardL.exists_localBump
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:47:56.274614+00:00
-- url     : https://prove2.me/theorems/77415795-4fe6-507a-a753-f70e29d12a91
-- title:
--   GJStandard L: exists local Bump
-- statement:
--   The GJStandard L construction uses the exists local Bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L22-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLBump.lean#L22-L92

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
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.GJStandardL.exists_localBump (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GL (Fin n) F) V) {ξ : V} (hξ : ξ ∈ smoothVectors π)
    (ℓ : Module.Dual ℂ V) {g₀ : GL (Fin n) F} (h0 : Parabolic.matrixCoeff π ξ ℓ g₀ ≠ 0) :
    ∃ Φ : Matrix (Fin n) (Fin n) F → ℂ, IsSchwartzBruhat Φ ∧ ∃ a : ℂ, a ≠ 0 ∧ ∀ s : ℂ,
      Integrable (fun g : GL (Fin n) F ↦ Φ (g : Matrix (Fin n) (Fin n) F) * Parabolic.matrixCoeff π ξ ℓ g *
        detPow g (s + ((n : ℂ) - 1) / 2)) μ ∧
      ∫⁻ g : GL (Fin n) F, ‖Φ (g : Matrix (Fin n) (Fin n) F) * Parabolic.matrixCoeff π ξ ℓ g *
        detPow g (s + ((n : ℂ) - 1) / 2)‖ₑ ∂μ ≠ 0 ∧
      zetaIntegral μ Φ (Parabolic.matrixCoeff π ξ ℓ) s = a * detPow g₀ (s + ((n : ℂ) - 1) / 2) := by sorry
