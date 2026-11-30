-- Prove2me | Theorems.hex_80.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_coordEquiv_40d77c85c1ae
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_coordEquiv_40d77c85c1ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:21.845136+00:00
-- url     : https://prove2.me/theorems/8047a812-eb38-59c9-af55-e63b953e01cc
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume pair E coord Equiv 40d77c85c1ae: P2 M Ground Theory Heights  Heights Finite Covolume pair E coord Equiv 40d77c85c1ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume pair E coord Equiv 40d77c85c1ae construction uses the P2 M Ground Theory Heights  Heights Finite Covolume pair E coord Equiv 40d77c85c1ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L60-L67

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_coordEquiv_40d77c85c1ae (h : HermitianForm F E W) (v : Basis ι E W) (x y : W) :
    pairE (gram h.toSesq v) (coordEquiv F v x) (coordEquiv F v y) = h.toSesq x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«pairE_coordEquiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_coordEquiv_40d77c85c1ae
