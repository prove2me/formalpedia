-- Prove2me | Theorems.hex_97.hex_51.Thm_GroundTheory_Automorphic_GJGlobal_centralSection_mul_reindex
-- name    : GroundTheory.Automorphic.GJGlobal.centralSection_mul_reindex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:19:10.60912+00:00
-- url     : https://prove2.me/theorems/97517565-b3a1-562e-8ec7-cbb8fa1c177a
-- title:
--   GJGlobal: central Section mul reindex
-- statement:
--   The GJGlobal construction uses the central Section mul reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L341-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L341-L347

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

theorem GroundTheory.Automorphic.GJGlobal.centralSection_mul_reindex (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n)
    (γ₁ γ₂ γ : GL (Fin n) K) :
    Reduction.centralSection K n t * (AdelicGLn.diagonal K n γ₁ * x)⁻¹ * AdelicGLn.diagonal K n γ *
        (AdelicGLn.diagonal K n γ₂ * y) =
      Reduction.centralSection K n t * x⁻¹ * AdelicGLn.diagonal K n (reindexGL γ₁ γ₂ γ) * y := by sorry
