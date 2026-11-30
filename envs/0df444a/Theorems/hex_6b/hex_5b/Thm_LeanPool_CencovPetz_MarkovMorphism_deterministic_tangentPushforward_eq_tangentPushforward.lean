-- Prove2me | Theorems.hex_6b.hex_5b.Thm_LeanPool_CencovPetz_MarkovMorphism_deterministic_tangentPushforward_eq_tangentPushforward
-- name    : LeanPool.CencovPetz.MarkovMorphism.deterministic_tangentPushforward_eq_tangentPushforward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:25:59.035505+00:00
-- url     : https://prove2.me/theorems/6b5bdd1b-ae25-4231-8e59-18b1bb8334ab
-- title:
--   Markov Morphism: deterministic tangent Pushforward eq tangent Pushforward
-- statement:
--   The Markov Morphism construction uses the deterministic tangent Pushforward eq tangent Pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CencovPetz/PermutationInvariance.lean#L53-L60
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CencovPetz/PermutationInvariance.lean#L53-L60

module
public import Definitions.hex_ff.hex_93.Def_LeanPool_CencovPetz_SufficientStatistic
public import Definitions.hex_fe.hex_86.Def_LeanPool_CencovPetz_MonotoneMetric
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Definitions.hex_58.hex_a3.Def_LeanPool_CencovPetz_LeftInverseIsometry
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_7a.hex_bd.Def_LeanPool_CencovPetz_PermutationInvariance
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
variable {α β : Type u} [Fintype α] [Fintype β]
open LeanPool.CencovPetz.MarkovMorphism

theorem LeanPool.CencovPetz.MarkovMorphism.deterministic_tangentPushforward_eq_tangentPushforward [DecidableEq β] (g : α → β)
    (hg : Function.Surjective g) (u : tangentSpace (α := α)) :
    (MarkovMorphism.deterministic (α := α) (β := β) g hg).tangentPushforward u =
      _root_.LeanPool.CencovPetz.tangentPushforward (α := α) (β := β) g u := by sorry
