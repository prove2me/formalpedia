-- Prove2me | Theorems.hex_7a.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFSecRed_proof_dc58c199601a
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PFSecRed_proof_dc58c199601a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:13.176523+00:00
-- url     : https://prove2.me/theorems/7ac8c505-a2e6-5160-8867-610cfbbd1cc1
-- title:
--   P2 M Ground Theory Heights  Heights Inter PFSec Red proof dc58c199601a: P2 M Ground Theory Heights  Heights Inter PFSec Red proof dc58c199601a
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter PFSec Red proof dc58c199601a construction uses the P2 M Ground Theory Heights  Heights Inter PFSec Red proof dc58c199601a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFSecRed.lean#L19-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFSecRed.lean#L19-L86

import Mathlib
import Definitions.hex_55.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFSecRed
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_2a.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFSecRed
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Inter_PFSecRed_proof_dc58c199601a
    (hMult : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      MultilinStatement F ι)
    (hDim : FibreDimStatement) : PFSecRed.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PFSecRed».«proof» := P2M_GroundTheory_Heights__Heights_Inter_PFSecRed_proof_dc58c199601a
