-- Prove2me | Theorems.hex_7f.hex_97.Thm_ChenCapacityTerminals_Exact_Arb_zero_weight_case
-- name    : ChenCapacityTerminals.Exact.Arb.zero_weight_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:40.501843+00:00
-- url     : https://prove2.me/theorems/7f9750bc-6337-57b2-a4d5-c0c2e2c2abea
-- title:
--   Corollary 5.1: with zero total weight both arboricities vanish and any two vertices attain $\Gamma_f$
-- statement:
--   This is the degenerate case at the end of the proof of Corollary 5.1: "With zero total weight both values are zero and any two vertices attain the fractional value."
--
--   Let an undirected multigraph have edges $e$ with endpoints $x(e),y(e)$ and nonnegative integer multiplicities $c_e$. For a vertex set $U$ write $c(E[U])$ for the total multiplicity of edges with both endpoints in $U$. The fractional arboricity is
--   $$\Gamma_f=\max_{|U|\ge2}\frac{c(E[U])}{|U|-1}.$$
--   If the total weight $c(E)=\sum_ec_e$ is zero, then:
--   1. every ratio $c(E[U])/(|U|-1)$ with $|U|\ge2$ is zero, so $\Gamma_f=0$;
--   2. every pair $\{a,b\}$ of distinct vertices attains the maximum;
--   3. the integral arboricity $\lceil\Gamma_f\rceil$ is zero.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1, last sentence: 'With zero total weight both values are zero and any two vertices attain the fractional value.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

open Finset in
theorem zero_weight_case {V E : Type} [DecidableEq V] (edges : Finset E) (x y : E → V) (c : E → ℕ)
    (hzero : edges.sum c = 0) :
    -- every density ratio c(E[U]) / (|U| - 1) over sets with |U| ≥ 2 vanishes ...
    (∀ U : Finset V, 2 ≤ U.card →
      (((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c : ℕ) : ℝ) / ((U.card : ℝ) - 1) = 0) ∧
    -- ... so any two distinct vertices attain the maximum (the fractional arboricity 0),
    (∀ a b : V, a ≠ b → ∀ U : Finset V, 2 ≤ U.card →
      (((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c : ℕ) : ℝ) / ((U.card : ℝ) - 1) ≤
        (((edges.filter fun e => x e ∈ ({a, b} : Finset V) ∧ y e ∈ ({a, b} : Finset V)).sum c : ℕ) : ℝ) /
          ((({a, b} : Finset V).card : ℝ) - 1)) ∧
    -- and the integral arboricity ⌈Γ_f⌉ = ⌈0⌉ is zero
    ⌈(0 : ℝ)⌉ = 0 := by sorry

end ChenCapacityTerminals.Exact.Arb
