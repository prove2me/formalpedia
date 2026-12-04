-- Prove2me | Theorems.hex_50.hex_cd.Thm_GroundTheory_Automorphic_GJGlobal_exists_norm_le_of_mem_siegelSet
-- name    : GroundTheory.Automorphic.GJGlobal.exists_norm_le_of_mem_siegelSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:19:15.873562+00:00
-- url     : https://prove2.me/theorems/50cdc095-9b58-57b3-9efa-a05c73aa6e68
-- title:
--   GJGlobal: exists norm le of mem siegel Set
-- statement:
--   The GJGlobal construction uses the exists norm le of mem siegel Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L214-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L214-L223

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.exists_norm_le_of_mem_siegelSet {ψ : AdelicGLn.AdelicGL K n → ℂ}
    (hψ : ψ ∈ AutomorphicForm.cuspForms K n) {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (hωB : ω ⊆ ((Reduction.adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) :
      Set (AdelicGLn.AdelicGL K n))) {t₀ : ℝ} (ht₀ : 0 < t₀) (N : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Reduction.siegelSet n ω t₀, x ∈ Reduction.normOneGL K n →
      ‖ψ x‖ ≤ C * (AutomorphicForm.height x ^ N)⁻¹ := by sorry
