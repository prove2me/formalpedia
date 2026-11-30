-- Prove2me | Theorems.hex_a7.hex_49.Thm_CapacitatedInventory_Discounted_lemma_1
-- name    : CapacitatedInventory.Discounted.lemma_1
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:19:22.541349+00:00
-- url     : https://prove2.me/theorems/a7498dc6-dc91-5808-827d-4b0b4f88ec1b
-- title:
--   Lemma 1 — moments of cumulative demand grow polynomially
-- statement:
--   Let $X_0, X_1, \dots$ be independent, identically distributed real random variables on a probability space, almost surely nonnegative, with finite moments $\mathbb E[X_0^q]<\infty$ for every integer $0\le q\le p$. Write $X^{(i)} = X_0+\dots+X_{i-1}$. Then for every integer $q$ with $0\le q\le p$ there is a constant $C_q$ such that
--   $$\mathbb E\big[(X^{(i)})^q\big]\le C_q\, i^q\qquad\text{for all } i = 1, 2, \dots,$$
--   that is, $\mathbb E[(X^{(i)})^q] = O(i^q)$.
--
--   In the paper, $X_t$ is the one-period demand $D_t$ (or its truncation $\max(D_t, b)$), and the lemma bounds the moments of the $i$-period demand $D^{(i)}$; it is the input to the polynomial cost bound of Theorem 1.
--
--   **Formalization Note** The moment is the integral of the nonnegative quantity $\max((X^{(i)})^q, 0)$ in $[0,\infty]$, so the bound also asserts that the moment is finite. (On the almost sure event where all $X_j \ge 0$, this quantity is $(X^{(i)})^q$.)
--
--   Differences from the source:
--   - generalization: D^(i) is the i-period demand: a sum of i.i.d. copies of the nonnegative demand D, which has a density and finite moments up to the positive integer p → any i.i.d., almost surely nonnegative real sequence on any probability space with finite moments of orders 0..p, any p : ℕ, no density; reason: the paper applies the lemma to max(D, b), which has no density; the demand sequence of the model is a special case
--   - reading: E[D^(i)]^q → E[(D^(i))^q]; reason: the proof's first equality E[D^(i)]^q = E(Σ D_t)^q shows the q-th moment is meant
--   - encoding: E[(D^(i))^q] = O(i^q) as i → ∞ → ∃ C, ∀ i ≥ 1, ∫⁻ ofReal((Σ_{j<i} X_j)^q) ≤ ofReal(C i^q); reason: each moment is finite, so a bound for large i is a bound for all i ≥ 1 with a larger constant; the [0,∞]-valued integral avoids the Bochner integral's value 0 on non-integrable functions
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 209 (PDF p. 2), Lemma 1; proof p. 210 (PDF p. 3)

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- **Lemma 1** (Federgruen–Zipkin 1986, p. 209). Let `X_0, X_1, …` be i.i.d. nonnegative random
variables with finite moments of all orders up to `p`, and `X^{(i)} = X_0 + ⋯ + X_{i-1}`. For each
integer `q` with `0 ≤ q ≤ p` there is a constant `C` with `E[(X^{(i)})^q] ≤ C i^q` for all `i ≥ 1`,
i.e. `E[(X^{(i)})^q] = O(i^q)`. -/
theorem lemma_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (p : ℕ)
    (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_nonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (h_moments : ∀ q : ℕ, q ≤ p → Integrable (fun ω => X 0 ω ^ q) P) :
    ∀ q : ℕ, q ≤ p → ∃ C : ℝ, ∀ i : ℕ, 1 ≤ i →
      ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ Finset.range i, X j ω) ^ q) ∂P ≤
        ENNReal.ofReal (C * (i : ℝ) ^ q) := by sorry

end CapacitatedInventory.Discounted
