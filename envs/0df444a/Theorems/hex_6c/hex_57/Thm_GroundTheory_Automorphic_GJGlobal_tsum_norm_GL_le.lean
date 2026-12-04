-- Prove2me | Theorems.hex_6c.hex_57.Thm_GroundTheory_Automorphic_GJGlobal_tsum_norm_GL_le
-- name    : GroundTheory.Automorphic.GJGlobal.tsum_norm_GL_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:04:01.29588+00:00
-- url     : https://prove2.me/theorems/6c57e943-be4c-5392-afc2-233f2bc44f17
-- title:
--   GJGlobal: tsum norm GL le
-- statement:
--   The GJGlobal construction uses the tsum norm GL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalBound.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalBound.lean#L47-L54

import Mathlib
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.tsum_norm_GL_le {Ψ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} (a b : Matrix (Fin n) (Fin n) 𝔸[K])
    (hs : Summable fun ξ : Matrix (Fin n) (Fin n) K => ‖Ψ (a * ratMat ξ * b)‖) :
    Summable (fun γ : GL (Fin n) K => ‖Ψ (a * ratMat (γ : Matrix (Fin n) (Fin n) K) * b)‖) ∧
      ∑' γ : GL (Fin n) K, ‖Ψ (a * ratMat (γ : Matrix (Fin n) (Fin n) K) * b)‖ ≤
        ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Ψ (a * ratMat ξ * b)‖ := by sorry
