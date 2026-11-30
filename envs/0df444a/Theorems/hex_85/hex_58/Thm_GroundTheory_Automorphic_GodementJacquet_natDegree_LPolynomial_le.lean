-- Prove2me | Theorems.hex_85.hex_58.Thm_GroundTheory_Automorphic_GodementJacquet_natDegree_LPolynomial_le
-- name    : GroundTheory.Automorphic.GodementJacquet.natDegree_LPolynomial_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:24:48.11713+00:00
-- url     : https://prove2.me/theorems/8558ee50-c7c9-5844-b76f-ae8441717990
-- title:
--   Godement Jacquet: nat Degree LPolynomial le
-- statement:
--   The Godement Jacquet construction uses the nat Degree LPolynomial le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedDegree.lean#L530-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedDegree.lean#L530-L535

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.GodementJacquet.natDegree_LPolynomial_le [NeZero n] [π.IsIrreducible] (hπ : IsAdmissible π) :
    (LPolynomial π).natDegree ≤ n := by sorry
