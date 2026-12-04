-- Prove2me | Theorems.hex_98.hex_4f.Thm_GroundTheory_Automorphic_GodementJacquet_qs_pow_mul_sqrtQ
-- name    : GroundTheory.Automorphic.GodementJacquet.qs_pow_mul_sqrtQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:10.843713+00:00
-- url     : https://prove2.me/theorems/984f793f-4116-5c9b-860c-44886217526b
-- title:
--   Godement Jacquet: qs pow mul sqrt Q
-- statement:
--   The Godement Jacquet construction uses the qs pow mul sqrt Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L89-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L89-L107

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.qs_pow_mul_sqrtQ (s : ℂ) (m : ℤ) (k : ℕ) :
    qs F (s + (m : ℂ) / 2) ^ k * sqrtQ F ^ (m * k) = qs F s ^ k := by sorry
