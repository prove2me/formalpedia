-- Prove2me | Theorems.hex_8b.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_apply_447993756108
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_apply_447993756108
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:29:47.887134+00:00
-- url     : https://prove2.me/theorems/8b34589b-280e-519b-9281-63c448ff2a81
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv apply 447993756108: P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv apply 447993756108
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv apply 447993756108 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume coord Equiv apply 447993756108 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L50-L52

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_apply_447993756108 (v : Basis ι E W) (x : W) (i : ι) :
    coordEquiv F v x i = (1 : F) ⊗ₜ[F] v.repr x i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«coordEquiv_apply» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_coordEquiv_apply_447993756108
