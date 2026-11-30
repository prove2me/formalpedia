-- Prove2me | Theorems.hex_af.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_exists_perm_mem_iff_b68270839e3a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_exists_perm_mem_iff_b68270839e3a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:25.949129+00:00
-- url     : https://prove2.me/theorems/afe2ad94-c7cb-5940-a9f2-2bc313719782
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Cycle Expand exists perm mem iff b68270839e3a: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Cycle Expand exists perm mem if
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Cycle Expand exists perm mem iff b68270839e3a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Cycle Expand exists perm mem iff b68270839e3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCycleExpand.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCycleExpand.lean#L23-L43

import Mathlib
import Definitions.hex_2b.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCycleExpand
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_b8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedNumberPolynomial
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_b4.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCycleExpand

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_exists_perm_mem_iff_b68270839e3a {D : ℕ} (s : Finset (Fin D)) :
    ∃ σ : Equiv.Perm (Fin D), ∀ j, ((σ j : ℕ) < s.card ↔ j ∈ s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockCycleExpand».«exists_perm_mem_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCycleExpand_exists_perm_mem_iff_b68270839e3a
