-- Prove2me | Theorems.hex_b4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_cover_2425702d701c
-- name    : P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_cover_2425702d701c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:51.857635+00:00
-- url     : https://prove2.me/theorems/b4d4841e-cebf-5291-b6c1-fec8d5ef06a0
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Stacked exists cover 2425702d701c: P2 M Ground Theory Heights  Heights Top Dual Stacked exists cover 2425702d701c
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Stacked exists cover 2425702d701c construction uses the P2 M Ground Theory Heights  Heights Top Dual Stacked exists cover 2425702d701c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopStacked.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopStacked.lean#L71-L74

import Mathlib
import Definitions.hex_43.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopStacked
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_bd.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleSub
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice
import Definitions.hex_be.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopStacked
import Theorems.hex_f4.hex_17.Thm_P2M_GroundTheory_Variant__N1_exists_cover_9d2526c7323e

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

theorem P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_cover_2425702d701c {F X : HermLattice K i} (hlt : X.lattice < F.lattice) :
    ∃ w ∈ F.lattice, w ∉ X.lattice ∧ ∀ N : Submodule (𝓞 K) (Fin i → K), X.lattice ≤ N →
      N ≤ X.lattice ⊔ Submodule.span (𝓞 K) {w} → N = X.lattice ∨ N = X.lattice ⊔ Submodule.span (𝓞 K) {w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualStacked».«exists_cover» := P2M_GroundTheory_Heights__Heights_TopDualStacked_exists_cover_2425702d701c
