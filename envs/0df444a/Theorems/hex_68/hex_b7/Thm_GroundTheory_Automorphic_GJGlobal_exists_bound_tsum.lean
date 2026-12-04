-- Prove2me | Theorems.hex_68.hex_b7.Thm_GroundTheory_Automorphic_GJGlobal_exists_bound_tsum
-- name    : GroundTheory.Automorphic.GJGlobal.exists_bound_tsum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:19:09.09448+00:00
-- url     : https://prove2.me/theorems/68b7fe78-f7c9-5393-b292-dd1765ffe51b
-- title:
--   GJGlobal: exists bound tsum
-- statement:
--   The GJGlobal construction uses the exists bound tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L240-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L240-L292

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

theorem GroundTheory.Automorphic.GJGlobal.exists_bound_tsum {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {ψ₁ ψ₂ : AdelicGLn.AdelicGL K n → ℂ}
    (h₁ : ψ₁ ∈ AutomorphicForm.cuspForms K n) (h₂ : ψ₂ ∈ AutomorphicForm.cuspForms K n) :
    ∃ C M : ℝ, 0 ≤ C ∧ ∀ x ∈ Reduction.normOneGL K n, ∀ y ∈ Reduction.normOneGL K n,
      ∀ t : {r : ℝ // 0 < r},
      Summable (fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ (((Reduction.centralSection K n t * x⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
      ‖ψ₂ x‖ * ‖ψ₁ y‖ * ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ (((Reduction.centralSection K n t *
        x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤ C * (max 1 (t : ℝ)⁻¹) ^ M := by sorry
