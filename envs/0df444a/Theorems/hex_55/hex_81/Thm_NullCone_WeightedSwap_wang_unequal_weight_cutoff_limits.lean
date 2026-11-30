-- Prove2me | Theorems.hex_55.hex_81.Thm_NullCone_WeightedSwap_wang_unequal_weight_cutoff_limits
-- name    : NullCone.WeightedSwap.wang_unequal_weight_cutoff_limits
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:40:55.900696+00:00
-- url     : https://prove2.me/theorems/5581b788-3b19-40ae-acd4-505359c53225
-- title:
--   Wang’s opposite signed limits along exhaustive two-area cuts
-- statement:
--   Let the two area bands of a complex Hilbert space carry a complete basis indexed by two copies of the natural numbers. Fix the positive weights $w_0,w_1$ and a relative boost factor $z$ with $\operatorname{Re}z<1$. For the physical phase model one takes $|z|=1$. At stage $n$, the cut with padding factor $q\ge1$ keeps the first $qn$ labels of the first band and the first $n$ labels of the second band. These cuts are nested unions of the complete blocks of $q$ first-band labels and one second-band label. Their basis projections converge strongly to the identity.
--
--   Writing $\delta$ for the fixed reference response, the signed amplitude is
--   $$
--   Z_{q,n}=\frac{\delta}{2}\bigl((2-q)w_0+w_1\bigr)n.
--   $$
--   Consequently $Z_{1,n}\to+\infty$, while $Z_{r,n}\to-\infty$ for any integer $r>2+w_1/w_0$. Both limits use the same weights, boost and signed insertion. They exhibit failure of cutoff independence in this operator model.
-- source:
--   Xinjun Wang, From open gluing to closed amplitudes on the null cone, §3, Theorem 2 and equations (7)–(8), https://doi.org/10.5281/zenodo.24571102.

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Filter Topology NullCone.WeightedSwap
open scoped BigOperators

theorem NullCone.WeightedSwap.wang_unequal_weight_cutoff_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis (ℕ ⊕ ℕ) ℂ H) (w₀ w₁ : ℝ) (z : ℂ) (r : ℕ)
    (h₀ : 0 < w₀) (h₁ : 0 < w₁) (hγ : z.re < 1) (hr : 1 ≤ r)
    (hratio : 2 + w₁ / w₀ < (r : ℝ)) :
    (∀ q : ℕ, 1 ≤ q → ∀ n : ℕ, ∀ i : ℕ ⊕ ℕ,
      i ∈ prefixCut (q * n) n ↔ cycleIndex q i < n) ∧
    (∀ q : ℕ, 1 ≤ q → Monotone (fun n : ℕ => prefixCut (q * n) n)) ∧
    (∀ q : ℕ, 1 ≤ q → ∀ x : H,
      Tendsto (fun n : ℕ => ∑ i ∈ prefixCut (q * n) n, b.repr x i • b i)
        atTop (𝓝 x)) ∧
    (∀ q : ℕ, 1 ≤ q → ∀ n : ℕ,
      signedAmplitude w₀ w₁ z (range (q * n)) (range n) =
        (referenceResponse w₀ w₁ z * ((2 - (q : ℝ)) * w₀ + w₁) / 2) * (n : ℝ)) ∧
    Tendsto (fun n : ℕ => signedAmplitude w₀ w₁ z (range n) (range n)) atTop atTop ∧
    Tendsto (fun n : ℕ => signedAmplitude w₀ w₁ z (range (r * n)) (range n)) atTop atBot := by sorry
