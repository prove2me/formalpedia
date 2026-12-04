-- Prove2me | Theorems.hex_6d.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_qs_shift_pow_mul_sqrtQ
-- name    : GroundTheory.Automorphic.GodementJacquet.qs_shift_pow_mul_sqrtQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:20:58.636139+00:00
-- url     : https://prove2.me/theorems/6d53b7ba-8ac0-53be-b335-ccc20aba1cca
-- title:
--   Godement Jacquet: qs shift pow mul sqrt Q
-- statement:
--   The Godement Jacquet construction uses the qs shift pow mul sqrt Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L200-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L200-L204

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
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.GodementJacquet.qs_shift_pow_mul_sqrtQ (s : ℂ) (k : ℕ) :
    qs F (s + ((n : ℂ) - 1) / 2) ^ k * sqrtQ F ^ (((n : ℤ) - 1) * k) = qs F s ^ k := by sorry
