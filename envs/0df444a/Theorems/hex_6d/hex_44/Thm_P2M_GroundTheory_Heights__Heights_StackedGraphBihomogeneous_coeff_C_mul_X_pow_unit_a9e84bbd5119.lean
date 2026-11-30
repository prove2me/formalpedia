-- Prove2me | Theorems.hex_6d.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_coeff_C_mul_X_pow_unit_a9e84bbd5119
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_coeff_C_mul_X_pow_unit_a9e84bbd5119
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:19.355527+00:00
-- url     : https://prove2.me/theorems/6d445608-b6eb-5d19-9c15-114b6dfbea2a
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous coeff C mul X pow unit a9e84bbd5119: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous coeff C mul X pow unit a9e84bbd5119
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous coeff C mul X pow unit a9e84bbd5119 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous coeff C mul X pow unit a9e84bbd5119 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L133-L140

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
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
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_coeff_C_mul_X_pow_unit_a9e84bbd5119 {R : Type*} [CommSemiring R] (r : R) (n e : ℕ) :
    coeff (Finsupp.single () e) (C r * X () ^ n : MvPolynomial Unit R) = if n = e then r else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«coeff_C_mul_X_pow_unit» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_coeff_C_mul_X_pow_unit_a9e84bbd5119
