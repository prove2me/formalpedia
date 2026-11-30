-- Prove2me | Theorems.hex_8c.hex_ae.Thm_GroundTheory_Automorphic_GodementJacquet_eval_dualSubst
-- name    : GroundTheory.Automorphic.GodementJacquet.eval_dualSubst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:43.682353+00:00
-- url     : https://prove2.me/theorems/8cae8e2a-129e-5f1e-b834-0b703caf9d78
-- title:
--   Godement Jacquet: eval dual Subst
-- statement:
--   The Godement Jacquet construction uses the eval dual Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L222-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFEGamma.lean#L222-L244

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

theorem GroundTheory.Automorphic.GodementJacquet.eval_dualSubst (R : RatFunc ℂ) {x : ℂ} (hx : x ≠ 0)
    (hR : R.denom.eval (qInv F / x) ≠ 0) :
    (dualSubst F R).eval (RingHom.id ℂ) x = R.eval (RingHom.id ℂ) (qInv F / x) := by sorry
