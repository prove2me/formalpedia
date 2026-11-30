-- Prove2me | Theorems.hex_81.hex_b1.Thm_SoficGroups_KunRootedWordPower_eventually_linear_pairedDefectWordAverage_pow
-- name    : SoficGroups.KunRootedWordPower.eventually_linear_pairedDefectWordAverage_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:25.142856+00:00
-- url     : https://prove2.me/theorems/81b1f294-862b-40aa-9d2b-90322b91859d
-- title:
--   SoficGroups.KunRootedWordPower.eventually_linear_pairedDefectWordAverage_pow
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
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise
universe u v w

theorem SoficGroups.KunRootedWordPower.eventually_linear_pairedDefectWordAverage_pow
    {G ι N : Type*} [Group G] [Fintype ι]
    {E : N → Type*}
    [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℂ (E n)]
    (l : Filter N) (s : ι → G)
    (L : ∀ n, E n →ₗ[ℂ] E n)
    (z : ∀ n, G × G → E n)
    (hbase : ∀ q, ∀ᶠ n in l,
      L n (z n q) = pairedWordAverage s (z n) 1 q)
    (k : ℕ) :
    ∀ᶠ n in l,
      ((L n) ^ k) (pairedDefectWordAverage s (z n) 0) =
        pairedDefectWordAverage s (z n) k := by sorry
