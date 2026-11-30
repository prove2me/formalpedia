-- Prove2me | Theorems.hex_6e.hex_82.Thm_PeterfalviProblem_commute_conj_of_le_closure_twisted
-- name    : PeterfalviProblem.commute_conj_of_le_closure_twisted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:34:07.016471+00:00
-- url     : https://prove2.me/theorems/6e8212b5-5c7e-5363-980f-f474f971f9d7
-- title:
--   Peterfalvi Problem: commute conj of le closure twisted
-- statement:
--   Let `P` be an abelian subgroup and `g ∈ G`. Let `σ : G → G` map `P` into `P` and be
--   multiplicative on `P`. Let `S ⊆ P` be a set such that
--
--   `(σ (σ s))^{g²} · (σ s)^g · s = 1` for every `s ∈ S`,
--
--   where `z^g = g⁻¹ z g`. Fix `t ∈ S`, and suppose that the elements `σ s`, for `s ∈ S` with
--   `s t ∈ S`, generate a subgroup that contains `P`. Then `t` commutes with `v^g` for every `v ∈ P`.
--
--   For each such `s`, the relations at `s`, `t` and `s t` satisfy the hypotheses of
--   `cross_commute_of_three_relations`. So `t` commutes with `(σ s)^g`. The elements `v` for which `t`
--   commutes with `v^g` form a subgroup.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L190-L230
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L190-L230

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]

theorem PeterfalviProblem.commute_conj_of_le_closure_twisted {P : Subgroup G}
    (hP : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) {g : G} (σ : G → G)
    (hσmul : ∀ a ∈ P, ∀ b ∈ P, σ (a * b) = σ a * σ b)
    (hσP : ∀ v ∈ P, σ v ∈ P) {S : Set G} (hSP : S ⊆ (P : Set G))
    (hrel : ∀ s ∈ S,
      (g⁻¹ * (g⁻¹ * σ (σ s) * g) * g) * (g⁻¹ * σ s * g) * s = 1)
    {t : G} (ht : t ∈ S)
    (hspan : P ≤ Subgroup.closure (σ '' {s | s ∈ S ∧ s * t ∈ S})) :
    ∀ v ∈ P, t * (g⁻¹ * v * g) = (g⁻¹ * v * g) * t := by sorry
