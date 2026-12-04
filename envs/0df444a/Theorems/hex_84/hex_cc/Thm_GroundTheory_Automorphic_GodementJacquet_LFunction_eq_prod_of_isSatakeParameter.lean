-- Prove2me | Theorems.hex_84.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_LFunction_eq_prod_of_isSatakeParameter
-- name    : GroundTheory.Automorphic.GodementJacquet.LFunction_eq_prod_of_isSatakeParameter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:40.713147+00:00
-- url     : https://prove2.me/theorems/84cc51af-fef9-56f4-9e25-bc10e84171bd
-- title:
--   Godement Jacquet: LFunction eq prod of is Satake Parameter
-- statement:
--   The Godement Jacquet construction uses the LFunction eq prod of is Satake Parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L347-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L347-L353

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

theorem GroundTheory.Automorphic.GodementJacquet.LFunction_eq_prod_of_isSatakeParameter [NeZero n] [π.IsIrreducible]
    (hπ : IsAdmissible π) (hK : fixedVectors π (integralGL F n) ≠ ⊥) (μ : Measure (GL (Fin n) F))
    [μ.IsHaarMeasure] {z : Fin n → ℂˣ} (hz : IsSatakeParameter π μ z) (s : ℂ) :
    LFunction π s = ∏ i, (1 - (z i : ℂ) * qs F s)⁻¹ := by sorry
