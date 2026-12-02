-- Prove2me | Theorems.hex_cd.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Targets_LelongSectionLimit_proof_962c6989cfdb
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LelongSectionLimit_proof_962c6989cfdb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:15:17.550768+00:00
-- url     : https://prove2.me/theorems/cdb6e9be-f546-5bc8-b533-49d347a45116
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lelong Section Limit proof 962c6989cfdb: P2 M Ground Theory Heights  Heights Targets Lelong Section Limit proof 962c6989cfdb
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lelong Section Limit proof 962c6989cfdb construction uses the P2 M Ground Theory Heights  Heights Targets Lelong Section Limit proof 962c6989cfdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLelongSectionLimit.lean#L63-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLelongSectionLimit.lean#L63-L119

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_76.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAddFirst
import Definitions.hex_3d.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDeLeSemiPos
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_0c.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegrePartition
import Definitions.hex_cc.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LogRegLineTensor
import Definitions.hex_ff.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LelongSectionLimit
import Definitions.hex_5a.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LelongChartLimit
import Definitions.hex_1b.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongSectionLimit
import Theorems.hex_98.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Inter_DeLeSemiPos_proof_75db1d36597c
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_43.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Inter_PtsAddFirst_proof_3b57906f00c1
import Theorems.hex_da.hex_35.Thm_P2M_GroundTheory_Heights__Heights_SegrePartition_proof_f67de1c4e35c
import Theorems.hex_c9.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Targets_PoincareLelongLimit_proof_654dc4062f27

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LelongSectionLimit_proof_962c6989cfdb (hInt : PtsIntegrableStatement) (hChart : LelongChartLimit.Statement) :
    LelongSectionLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LelongSectionLimit».«proof» := P2M_GroundTheory_Heights__Heights_Targets_LelongSectionLimit_proof_962c6989cfdb
