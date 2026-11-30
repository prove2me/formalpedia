-- Prove2me | Theorems.hex_60.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_DualStdBaseChange_proof_e805093ff54a
-- name    : P2M_GroundTheory_Heights__Heights_DualStdBaseChange_proof_e805093ff54a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:22:33.330898+00:00
-- url     : https://prove2.me/theorems/609fe77a-f443-53e2-aec9-c648bb8a5188
-- title:
--   P2 M Ground Theory Heights  Heights Dual Std Base Change proof e805093ff54a: P2 M Ground Theory Heights  Heights Dual Std Base Change proof e805093ff54a
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Std Base Change proof e805093ff54a construction uses the P2 M Ground Theory Heights  Heights Dual Std Base Change proof e805093ff54a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBaseChange.lean#L54-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBaseChange.lean#L54-L83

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
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_66.hex_91.Thm_P2M_GroundTheory_Heights__Heights_DualArithVar_proof_4a52428ded73
import Theorems.hex_ed.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_DualLineSemipositive_proof_e177cbc37e01
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9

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
open StandardDualBaseChange

theorem P2M_GroundTheory_Heights__Heights_DualStdBaseChange_proof_e805093ff54a (hCM : ChangeOfModelStatement) (hGr : GraphStatement)
    (hGF : GenFibreExistsStatement)
    (hEU : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hBP : DualStdBasePtFree.Statement) (hIm : DualStdImageBot.Statement)
    (hDeg : DualStdGenDeg.Statement) (hMet : DualStdMetricPull.Statement) :
    DualStdBaseChange.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStdBaseChange».«proof» := P2M_GroundTheory_Heights__Heights_DualStdBaseChange_proof_e805093ff54a
