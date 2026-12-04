-- Prove2me | Theorems.hex_ab.hex_c0.Thm_GroundTheory_Automorphic_GJGlobal_twisted_poisson
-- name    : GroundTheory.Automorphic.GJGlobal.twisted_poisson
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:05.695163+00:00
-- url     : https://prove2.me/theorems/abc04f63-198f-59f8-8cdd-4a759cd1f32a
-- title:
--   GJGlobal: twisted poisson
-- statement:
--   The GJGlobal construction uses the twisted poisson property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L329-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L329-L361

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Twist

theorem GroundTheory.Automorphic.GJGlobal.twisted_poisson {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} (hΦ : Φ ∈ matrixSchwartzBruhat K n)
    (a b : AdelicGLn.AdelicGL K n) :
    Summable (fun ξ : Matrix (Fin n) (Fin n) K =>
      ‖Φ ((a : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (b : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
    Summable (fun ξ : Matrix (Fin n) (Fin n) K =>
      ‖adelicMatrixFourier K Φ (((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat ξ * ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
    ∑' ξ : Matrix (Fin n) (Fin n) K,
        Φ ((a : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (b : Matrix (Fin n) (Fin n) 𝔸[K])) =
      ((((detModule K n a : ℝ) * (detModule K n b : ℝ)) ^ n)⁻¹ : ℂ) *
        ∑' ξ : Matrix (Fin n) (Fin n) K,
          adelicMatrixFourier K Φ (((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
            ratMat ξ * ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])) := by sorry
