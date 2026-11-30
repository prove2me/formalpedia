-- Prove2me | Theorems.hex_58.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_StandardDualBaseChange_exists_linForm_not_mem_f34e808302e0
-- name    : P2M_GroundTheory_Heights__Heights_StandardDualBaseChange_exists_linForm_not_mem_f34e808302e0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:56:07.831491+00:00
-- url     : https://prove2.me/theorems/582db804-b87f-5324-a3da-774a1cf6e481
-- title:
--   P2 M Ground Theory Heights  Heights Standard Dual Base Change exists lin Form not mem f34e808302e0: P2 M Ground Theory Heights  Heights Standard Dual Base Change exists lin Form not mem f34e808302e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Standard Dual Base Change exists lin Form not mem f34e808302e0 construction uses the P2 M Ground Theory Heights  Heights Standard Dual Base Change exists lin Form not mem f34e808302e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBaseChange.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBaseChange.lean#L34-L48

import Mathlib
import Definitions.hex_60.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStdBaseChange
import Definitions.hex_89.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemDualLatticeStandard
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
open GroundTheory.Heights₂.Heights.StandardDualBaseChange
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StandardDualBaseChange_exists_linForm_not_mem_f34e808302e0 (b : Module.Basis T ℤ (dualLattice (HermLattice.standard K i)))
    (hP : IsArithVar (dualIdeal b) i)
    (hBP : IsBasePtFree (K₂ := Unit) (ι₂ := PBlk i) (dualIdeal b) (linForm (ι₂ := PBlk i) (dualStdCoordMat b))) :
    ∀ k₂ : Unit, ∃ j, linForm (ι₂ := PBlk i) (dualStdCoordMat b) ⟨k₂, j⟩ ∉ dualIdeal b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StandardDualBaseChange».«exists_linForm_not_mem» := P2M_GroundTheory_Heights__Heights_StandardDualBaseChange_exists_linForm_not_mem_f34e808302e0
