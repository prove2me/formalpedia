-- Prove2me | Theorems.hex_6f.hex_08.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphFirst_mem_97543c5fd9d0
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphFirst_mem_97543c5fd9d0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:57.266135+00:00
-- url     : https://prove2.me/theorems/6f08f798-47c1-5488-9eb0-7007aa3ede24
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph First mem 97543c5fd9d0: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph First mem 97543c5fd9
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph First mem 97543c5fd9d0 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric graph First mem 97543c5fd9d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L197-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L197-L238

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphFirst_mem_97543c5fd9d0 {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {V W : Ideal (MRing (stackedBlocks T))}
    (hV : stackedBase b' a ≤ V) {c : T} (hc : graphFirst c ∉ V) (hVW : V ≤ W) (hcW : graphFirst c ∈ W)
    (hW : W.IsPrime) (t : T) : graphFirst t ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«graphFirst_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphFirst_mem_97543c5fd9d0
