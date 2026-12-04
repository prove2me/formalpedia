-- Prove2me | Theorems.hex_b4.hex_45.Thm_GroundTheory_Automorphic_GJGlobal_coe_mul_ratMat_mul_reindex
-- name    : GroundTheory.Automorphic.GJGlobal.coe_mul_ratMat_mul_reindex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:19:12.578728+00:00
-- url     : https://prove2.me/theorems/b4454118-73dc-5a78-a45e-e220e9279479
-- title:
--   GJGlobal: coe mul rat Mat mul reindex
-- statement:
--   The GJGlobal construction uses the coe mul rat Mat mul reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L165-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L165-L175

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

theorem GroundTheory.Automorphic.GJGlobal.coe_mul_ratMat_mul_reindex (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n)
    (γ₁ γ₂ : GL (Fin n) K) (ξ : Matrix (Fin n) (Fin n) K) :
    ((Reduction.centralSection K n t * (AdelicGLn.diagonal K n γ₁ * x)⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
        ((AdelicGLn.diagonal K n γ₂ * y : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      ((Reduction.centralSection K n t * x⁻¹ : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat (((γ₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ξ *
          (γ₂ : Matrix (Fin n) (Fin n) K)) * (y : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
