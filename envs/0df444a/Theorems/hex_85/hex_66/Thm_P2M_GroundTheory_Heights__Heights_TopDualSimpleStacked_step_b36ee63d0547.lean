-- Prove2me | Theorems.hex_85.hex_66.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_step_b36ee63d0547
-- name    : P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_step_b36ee63d0547
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:50:22.215762+00:00
-- url     : https://prove2.me/theorems/85665fe4-42ae-57d0-a38c-05f15dad9353
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Simple Stacked step b36ee63d0547: P2 M Ground Theory Heights  Heights Top Dual Simple Stacked step b36ee63d0547
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Simple Stacked step b36ee63d0547 construction uses the P2 M Ground Theory Heights  Heights Top Dual Simple Stacked step b36ee63d0547 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopSimpleStacked.lean#L191-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopSimpleStacked.lean#L191-L244

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Theorems.hex_af.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inl
import Theorems.hex_f9.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inr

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
open IndefiniteRowSideFullHecke.Inter

theorem P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_step_b36ee63d0547 (hHor : DualStackedGraphHorizontal.Statement) {F F' : HermLattice K i}
    {b : Module.Basis T ℤ (dualLattice F)} (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b)))
    {b' : Module.Basis T ℤ (dualLattice F')} (hb' : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b')))
    {a : T → ℤ} (hi : 1 ≤ i) (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (ha : ∀ t, a t ≠ 0)
    {II : IntersectionSystem} (hII : IsIntersectionSystem II) {n : ℕ}
    (hΓ : IsArithVar (stackedGraph b' a) (n + 1)) (hprime : (dualIdeal b').IsPrime) {t : T}
    (ht : (C (a t) * X ⟨(), t⟩ : MRing (dualBlocks T)) ∉ dualIdeal b')
    (L : Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (stackedBlocks T)) (hL : ∀ j, IsSmoothHerm (L j)) :
    II (Unit ⊕ Unit) (stackedBlocks T) (stackedGraph b' a) (n + 1)
        (Fin.snoc L (pullHerm (isBlockMap_inr (ι := dualBlocks T)) (dualLine F.withStdMetric b hb))) -
      II (Unit ⊕ Unit) (stackedBlocks T) (stackedGraph b' a) (n + 1)
        (Fin.snoc L (pullHerm (isBlockMap_inl (ι₂ := dualBlocks T)) (dualLine F'.withStdMetric b' hb'))) =
      vertR (stackedGraph b' a) L (graphSecond t) - vertR (stackedGraph b' a) L (C (a t) * graphFirst t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualSimpleStacked».«step» := P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_step_b36ee63d0547
