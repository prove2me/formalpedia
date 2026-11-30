-- Prove2me | Theorems.hex_68.hex_06.Thm_GroundTheory_Automorphic_GodementJacquet_dualSubst_algebraMap
-- name    : GroundTheory.Automorphic.GodementJacquet.dualSubst_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:39.1867+00:00
-- url     : https://prove2.me/theorems/68069a8e-a692-5c9b-9425-e5d882afb497
-- title:
--   Godement Jacquet: dual Subst algebra Map
-- statement:
--   The Godement Jacquet construction uses the dual Subst algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L208-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L208-L213

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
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
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.dualSubst_algebraMap (p : ℂ[X]) :
    dualSubst F (algebraMap ℂ[X] (RatFunc ℂ) p) = aeval (dualVar F) p := by sorry
