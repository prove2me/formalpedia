-- Prove2me | Theorems.hex_c8.hex_91.Thm_GroundTheory_Automorphic_GJGlobal_exists_tsum_norm_le_siegel
-- name    : GroundTheory.Automorphic.GJGlobal.exists_tsum_norm_le_siegel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:38.330488+00:00
-- url     : https://prove2.me/theorems/c8912b53-efc6-5cb9-a04c-cfc8cece6d4a
-- title:
--   GJGlobal: exists tsum norm le siegel
-- statement:
--   The GJGlobal construction uses the exists tsum norm le siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L108-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L108-L163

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

theorem GroundTheory.Automorphic.GJGlobal.exists_tsum_norm_le_siegel {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (t₀ : ℝ) {M : ℕ} (hM : Module.finrank ℝ (Fin n × Fin n → mixedEmbedding.mixedSpace K) < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Reduction.siegelSet n ω t₀, ∀ y ∈ Reduction.siegelSet n ω t₀,
      ∀ t : {r : ℝ // 0 < r},
      Summable (fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ (((Reduction.centralSection K n t * x⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
      ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ (((Reduction.centralSection K n t * x⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤
        C * (max 1 (centralScale (K := K) n t)⁻¹) ^ M *
          (AutomorphicForm.height x * AutomorphicForm.height y) ^ M := by sorry
