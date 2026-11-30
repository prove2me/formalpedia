-- Prove2me | Theorems.hex_63.hex_09.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:43:23.742532+00:00
-- url     : https://prove2.me/theorems/63099932-8688-5598-b0a2-f38e9ad67dfb
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta Hom apply 68b83cac5cc5: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta Hom apply 68b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta Hom apply 68b83cac5cc5 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound theta Hom apply 68b83cac5cc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L176-L178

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
variable {F F' : HermLattice K i} (P : Ideal (MRing (stackedBlocks T))) [P.IsPrime]
variable {P}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5 {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (hc : graphFirst c ∉ P) (μ : 𝓞 K) : thetaHom hab hP hc μ = theta P b' c μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«thetaHom_apply» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5
