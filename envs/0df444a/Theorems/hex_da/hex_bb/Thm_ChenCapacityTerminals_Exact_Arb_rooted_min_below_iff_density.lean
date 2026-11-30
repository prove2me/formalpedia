-- Prove2me | Theorems.hex_da.hex_bb.Thm_ChenCapacityTerminals_Exact_Arb_rooted_min_below_iff_density
-- name    : ChenCapacityTerminals.Exact.Arb.rooted_min_below_iff_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:24:47.901235+00:00
-- url     : https://prove2.me/theorems/dabb024e-b714-5c58-bd24-8c324a676550
-- title:
--   Corollary 5.1: rooted minimum $<q$ in the assignment network iff $\Gamma_f>q$
-- statement:
--   This is the threshold criterion of Corollary 5.1: in the directed assignment network, the rooted minimum cut is strictly below $q$ exactly when the fractional arboricity exceeds $q$.
--
--   Take a loopless multigraph with edge records $e$, endpoints $p_1(e)\ne p_2(e)$ and weights $c(e)$. Fix an assignment of shares $s(e)$ to $p_1(e)$ and $c(e)-s(e)$ to $p_2(e)$. The directed network has an arc from each endpoint to the other carrying the other's share, and an arc $r\to x$ of capacity $q-a_x$, where $a_x$ is the total share at $x$. Then
--   $$\exists\,U\ne\emptyset:\ f(U)<q\quad\Longleftrightarrow\quad\exists\,U,\ |U|\ge2:\ \frac{c(E[U])}{|U|-1}>q ,$$
--   where $f(U)$ is the entering capacity of $U$ and $c(E[U])$ is the weight of edges inside $U$. The right side says $\Gamma_f>q$, where $\Gamma_f$ is the fractional arboricity.
--
--   In the paper: "The entering capacity of a nonempty set $U$ excluding $r$ is now $q|U|-c(E[U])$ … A singleton has value $q$, so the rooted minimum is strictly less than $q$ exactly when $\Gamma_f>q$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'A singleton has value q, so the rooted minimum is strictly less than q exactly when Γf > q.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

open Finset in
theorem rooted_min_below_iff_density {V E : Type} [DecidableEq V] (edges : Finset E) (p₁ p₂ : E → V)
    (c s : E → ℝ) (q : ℝ) (hloop : ∀ e ∈ edges, p₁ e ≠ p₂ e) :
    -- some nonempty rooted side of the directed assignment network has value below q ...
    (∃ U : Finset V, U.Nonempty ∧
      ((U.sum fun x => q - edges.sum fun e =>
          (if p₁ e = x then s e else 0) + (if p₂ e = x then c e - s e else 0)) +
        (edges.sum fun e => if p₂ e ∉ U ∧ p₁ e ∈ U then s e else 0) +
        (edges.sum fun e => if p₁ e ∉ U ∧ p₂ e ∈ U then c e - s e else 0)) < q) ↔
    -- ... iff some vertex set with at least two vertices has density c(E[U])/(|U|-1) above q
    (∃ U : Finset V, 2 ≤ U.card ∧
      q < (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) / ((U.card : ℝ) - 1)) := by sorry

end ChenCapacityTerminals.Exact.Arb
