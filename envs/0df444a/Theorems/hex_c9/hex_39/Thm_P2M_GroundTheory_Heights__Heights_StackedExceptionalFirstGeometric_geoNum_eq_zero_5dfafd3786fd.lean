-- Prove2me | Theorems.hex_c9.hex_39.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_geoNum_eq_zero_5dfafd3786fd
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_geoNum_eq_zero_5dfafd3786fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:55.414507+00:00
-- url     : https://prove2.me/theorems/c939a66f-9449-536b-bc22-e3d01ba8c17d
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric geo Num eq zero 5dfafd3786fd: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric geo Num eq zero 5dfafd3786
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric geo Num eq zero 5dfafd3786fd construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric geo Num eq zero 5dfafd3786fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L253-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L253-L281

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_geoNum_eq_zero_5dfafd3786fd {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {E : Ideal (MRing (stackedBlocks T))}
    (hE : stackedBase b' a ≤ E) :
    ∀ (n : ℕ) (V : Ideal (MRing (stackedBlocks T))) (d : Fin n → Unit ⊕ Unit → ℤ), E ≤ V →
      (∃ j, d j (Sum.inr ()) = 0) → geoNum n V d = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«geoNum_eq_zero» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_geoNum_eq_zero_5dfafd3786fd
