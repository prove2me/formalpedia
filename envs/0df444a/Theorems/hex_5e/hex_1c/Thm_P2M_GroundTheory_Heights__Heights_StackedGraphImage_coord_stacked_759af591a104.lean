-- Prove2me | Theorems.hex_5e.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_coord_stacked_759af591a104
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphImage_coord_stacked_759af591a104
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:01.472574+00:00
-- url     : https://prove2.me/theorems/5e1ceb2b-303b-5fb3-9d14-a88b65fcf41a
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Image coord stacked 759af591a104: P2 M Ground Theory Heights  Heights Stacked Graph Image coord stacked 759af591a104
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Image coord stacked 759af591a104 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Image coord stacked 759af591a104 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphImage.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphImage.lean#L22-L27

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_68.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphImage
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphImage
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
omit [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphImage_coord_stacked_759af591a104 {F F' : HermLattice K i} {b : Module.Basis T ℤ (dualLattice F)}
    {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (p : Σ _ : Unit, T) :
    dualLatticeCoord b p = (a p.2 : ProjField K i) * dualLatticeCoord b' p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphImage».«coord_stacked» := P2M_GroundTheory_Heights__Heights_StackedGraphImage_coord_stacked_759af591a104
