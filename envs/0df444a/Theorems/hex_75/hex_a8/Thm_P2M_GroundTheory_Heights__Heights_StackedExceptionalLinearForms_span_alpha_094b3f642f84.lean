-- Prove2me | Theorems.hex_75.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_span_alpha_094b3f642f84
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_span_alpha_094b3f642f84
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:42:51.328439+00:00
-- url     : https://prove2.me/theorems/75a8d442-61ca-4b60-8780-43c26f2a71a1
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms span alpha 094b3f642f84: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms span alpha 094b3f642f84
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms span alpha 094b3f642f84 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Forms span alpha 094b3f642f84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinear.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinear.lean#L17-L24

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_e2.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinear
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearForms
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
  {k : Type} [Field k] {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
  {α : T → k} {M : T → Fin i → k}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_span_alpha_094b3f642f84 (h : IsExcResidueData b b' α M) : Submodule.span ℤ (Set.range α) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearForms».«span_alpha» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_span_alpha_094b3f642f84
