-- Prove2me | Theorems.hex_7f.hex_9c.Thm_SoficGroups_KunRootedWordPower_rooted_real_markov_iterate_residual_sqrt_eq
-- name    : SoficGroups.KunRootedWordPower.rooted_real_markov_iterate_residual_sqrt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:29.358829+00:00
-- url     : https://prove2.me/theorems/7f9c34d4-cd01-4ac0-9fe5-c02fdb1d2bf4
-- title:
--   SoficGroups.KunRootedWordPower.rooted_real_markov_iterate_residual_sqrt_eq
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunRootedWordPower
open Filter Topology
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise symmDiff
universe u
attribute [local instance] SoficGroups.KunRootedWordPower.rootedSparseModelDecidableEq

theorem SoficGroups.KunRootedWordPower.rooted_real_markov_iterate_residual_sqrt_eq
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (p : ι → Equiv.Perm V) (T : Finset V) (k : ℕ) :
    Real.sqrt
      (∑ x : V,
        (SoficGroups.KunActualFinalRestrictedVariation.realMarkov p
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T))) x -
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) x)) ^ 2) =
      ‖((permutationMarkov p)^[k + 1])
          (indicatorVector
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) -
        ((permutationMarkov p)^[k])
          (indicatorVector
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T))‖ := by sorry
