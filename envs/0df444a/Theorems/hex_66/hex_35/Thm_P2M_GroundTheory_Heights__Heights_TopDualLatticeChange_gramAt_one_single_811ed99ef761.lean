-- Prove2me | Theorems.hex_66.hex_35.Thm_P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_gramAt_one_single_811ed99ef761
-- name    : P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_gramAt_one_single_811ed99ef761
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:21:55.663204+00:00
-- url     : https://prove2.me/theorems/6635bf77-33aa-4da4-9c9e-a4b1e5cf393a
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Lattice Change gram At one single 811ed99ef761: P2 M Ground Theory Heights  Heights Top Dual Lattice Change gram At one single 811ed99ef761
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Lattice Change gram At one single 811ed99ef761 construction uses the P2 M Ground Theory Heights  Heights Top Dual Lattice Change gram At one single 811ed99ef761 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopLatticeChange.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopLatticeChange.lean#L30-L38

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
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_gramAt_one_single_811ed99ef761 (σ : K →+* ℂ) :
    gramAt (1 : Matrix (Fin i) (Fin i) ℂ) σ (fun j : Fin i => (Pi.single j 1 : Fin i → K)) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualLatticeChange».«gramAt_one_single» := P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_gramAt_one_single_811ed99ef761
