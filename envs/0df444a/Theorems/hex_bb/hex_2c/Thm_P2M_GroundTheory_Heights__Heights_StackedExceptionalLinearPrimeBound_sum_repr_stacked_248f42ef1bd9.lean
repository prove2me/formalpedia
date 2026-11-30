-- Prove2me | Theorems.hex_bb.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_sum_repr_stacked_248f42ef1bd9
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_sum_repr_stacked_248f42ef1bd9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:11.633042+00:00
-- url     : https://prove2.me/theorems/bb2c5a14-85da-586d-9779-93693a04a50f
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sum repr stacked 248f42ef1bd9: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sum repr stacked 24
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sum repr stacked 248f42ef1bd9 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sum repr stacked 248f42ef1bd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L212-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L212-L219

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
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
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable {F F' : HermLattice K i} {P : Ideal (MRing (stackedBlocks T))} [P.IsPrime]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_sum_repr_stacked_248f42ef1bd9 {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (ψ : dualLattice F) :
    ∑ s, (b.repr ψ s * a s) • (b' s : Fin i → K) = ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«sum_repr_stacked» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_sum_repr_stacked_248f42ef1bd9
