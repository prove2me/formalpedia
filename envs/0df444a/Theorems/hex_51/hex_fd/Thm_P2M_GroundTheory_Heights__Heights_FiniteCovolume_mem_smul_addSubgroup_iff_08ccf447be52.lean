-- Prove2me | Theorems.hex_51.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_smul_addSubgroup_iff_08ccf447be52
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_smul_addSubgroup_iff_08ccf447be52
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:01.806134+00:00
-- url     : https://prove2.me/theorems/51fd251b-7c8a-5784-ac02-25d3bbef4ef7
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mem smul add Subgroup iff 08ccf447be52: P2 M Ground Theory Heights  Heights Finite Covolume mem smul add Subgroup iff 08ccf447be52
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mem smul add Subgroup iff 08ccf447be52 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mem smul add Subgroup iff 08ccf447be52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L139-L141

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
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)
variable {b h v}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_smul_addSubgroup_iff_08ccf447be52 (γ : h.unitaryGroup) (S : AddSubgroup W) (x : W) :
    x ∈ γ • S ↔ γ⁻¹ • x ∈ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mem_smul_addSubgroup_iff» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_smul_addSubgroup_iff_08ccf447be52
