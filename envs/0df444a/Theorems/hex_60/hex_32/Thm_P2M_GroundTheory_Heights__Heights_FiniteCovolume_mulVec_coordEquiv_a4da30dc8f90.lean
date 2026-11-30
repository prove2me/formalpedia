-- Prove2me | Theorems.hex_60.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_coordEquiv_a4da30dc8f90
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_coordEquiv_a4da30dc8f90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:29:54.970299+00:00
-- url     : https://prove2.me/theorems/603259e7-7488-52e4-96db-afed69f2755b
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mul Vec coord Equiv a4da30dc8f90: P2 M Ground Theory Heights  Heights Finite Covolume mul Vec coord Equiv a4da30dc8f90
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mul Vec coord Equiv a4da30dc8f90 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mul Vec coord Equiv a4da30dc8f90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L79-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L79-L97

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
variable (h : HermitianForm F E W) (v : Basis ι E W)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_coordEquiv_a4da30dc8f90 (γ : h.unitaryGroup) (y : W) :
    unitaryMat ((unitaryPointsRationalEquivHermitian F E h v).symm γ) *ᵥ coordEquiv F v y =
      coordEquiv F v ((γ : W ≃ₗ[E] W) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mulVec_coordEquiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_coordEquiv_a4da30dc8f90
