-- Prove2me | Theorems.hex_98.hex_66.Thm_P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_smul_mem_6d99cb083b9b
-- name    : P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_smul_mem_6d99cb083b9b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:50.829082+00:00
-- url     : https://prove2.me/theorems/98665c00-8798-5449-bd13-8fa0d7c4ba52
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Stacked exists smul mem 6d99cb083b9b: P2 M Ground Theory Heights  Heights Top Dual Stacked exists smul mem 6d99cb083b9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Stacked exists smul mem 6d99cb083b9b construction uses the P2 M Ground Theory Heights  Heights Top Dual Stacked exists smul mem 6d99cb083b9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopStacked.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopStacked.lean#L67-L69

import Mathlib
import Definitions.hex_43.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopStacked
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_bd.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleSub
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice
import Definitions.hex_be.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopStacked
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
open ReciprocityTheory.ChartRestriction.G.Geo NumberField
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_smul_mem_6d99cb083b9b (X : HermLattice K i) (v : Fin i → K) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ c • v ∈ X.lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualStacked».«exists_smul_mem» := P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_smul_mem_6d99cb083b9b
