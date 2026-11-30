-- Prove2me | Theorems.hex_84.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_apply_b4b42e52ca4b
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_apply_b4b42e52ca4b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:42:22.770131+00:00
-- url     : https://prove2.me/theorems/840e2b3f-7aaf-5359-8f44-9789e2a73e93
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val apply b4b42e52ca4b: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val apply b4b42e52
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val apply b4b42e52ca4b construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound sec Val apply b4b42e52ca4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L202-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L202-L203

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_apply_b4b42e52ca4b (b : Module.Basis T ℤ (dualLattice F)) (ψ : dualLattice F) :
    secVal P b ψ = toFrac P (linS fun t => b.repr ψ t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«secVal_apply» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_apply_b4b42e52ca4b
