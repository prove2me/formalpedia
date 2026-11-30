-- Prove2me | Theorems.hex_87.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_standard_degree_f76fc388e840
-- name    : P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_standard_degree_f76fc388e840
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:10:46.135268+00:00
-- url     : https://prove2.me/theorems/87c1adba-acc0-4e76-ac61-d0d25fd79c5b
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Lattice Change standard degree f76fc388e840: P2 M Ground Theory Heights  Heights Top Dual Lattice Change standard degree f76fc388e840
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Lattice Change standard degree f76fc388e840 construction uses the P2 M Ground Theory Heights  Heights Top Dual Lattice Change standard degree f76fc388e840 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopLatticeChange.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopLatticeChange.lean#L40-L53

import Mathlib
import Definitions.hex_fe.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ScaledExample
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSubLattice
import Definitions.hex_d6.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeBasisExists
import Definitions.hex_61.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualEmbBijective
import Definitions.hex_e9.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopLatticeChange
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
open ReciprocityTheory.ChartRestriction.G.Geo NumberField Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualLatticeChange
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_standard_degree_f76fc388e840 : (HermLattice.standard K i).degree = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualLatticeChange».«standard_degree» := P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_standard_degree_f76fc388e840
