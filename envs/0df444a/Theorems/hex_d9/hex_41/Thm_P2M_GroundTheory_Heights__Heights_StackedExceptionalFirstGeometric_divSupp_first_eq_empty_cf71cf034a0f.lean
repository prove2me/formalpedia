-- Prove2me | Theorems.hex_d9.hex_41.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_divSupp_first_eq_empty_cf71cf034a0f
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_divSupp_first_eq_empty_cf71cf034a0f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:55.391707+00:00
-- url     : https://prove2.me/theorems/d941365f-efe6-5b1c-9c9f-9348579d4193
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric div Supp first eq empty cf71cf034a0f: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric div Supp first eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric div Supp first eq empty cf71cf034a0f construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric div Supp first eq empty cf71cf034a0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L240-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L240-L251

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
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
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_divSupp_first_eq_empty_cf71cf034a0f {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {V : Ideal (MRing (stackedBlocks T))}
    (hV : stackedBase b' a ≤ V) {c : T} (hc : graphFirst c ∉ V) : divSupp V (graphFirst c) = ∅ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«divSupp_first_eq_empty» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_divSupp_first_eq_empty_cf71cf034a0f
