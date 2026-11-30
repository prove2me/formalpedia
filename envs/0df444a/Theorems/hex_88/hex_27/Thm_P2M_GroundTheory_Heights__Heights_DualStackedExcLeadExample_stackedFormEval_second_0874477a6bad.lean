-- Prove2me | Theorems.hex_88.hex_27.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:19.934132+00:00
-- url     : https://prove2.me/theorems/8827e898-2d09-5e03-a006-6a0934672fc2
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval second 0874477a6bad: P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval second 0874
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval second 0874477a6bad construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval second 0874477a6bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L46-L49

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcLeadExample

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
    (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) (t : T) :
    stackedFormEval b b' (graphSecond t) = ∑ j, C ((b t : Fin i → K) j) * X j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcLeadExample».«stackedFormEval_second» := P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad
