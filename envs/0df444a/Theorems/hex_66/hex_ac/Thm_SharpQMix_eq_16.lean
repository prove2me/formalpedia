-- Prove2me | Theorems.hex_66.hex_ac.Thm_SharpQMix_eq_16
-- name    : SharpQMix.eq_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:51.424862+00:00
-- url     : https://prove2.me/theorems/66ac8b92-a992-52cc-b1c1-dbf3e09531f9
-- title:
--   Eq. (16) — $\|[A,\log B]\|_1\le h_2(p)$ in finite dimension
-- statement:
--   Let $A,B$ be positive semidefinite matrices on a finite-dimensional complex Hilbert space with $A\le B$, $\operatorname{Tr}B=1$, and let $p=\operatorname{Tr}A\in[0,1]$. With $\log B$ taken on $\operatorname{supp}B$,
--
--   $$
--   \|[A,\log B]\|_1\le h_2(p)=-p\log p-(1-p)\log(1-p).
--   $$
--
--   Moreover, for $0<p<1$ and $q=1-p$, the integral bound of (16) evaluates exactly (both integrands being integrable):
--
--   $$
--   pq\int_0^1 dt\,\frac{1}{q+pt}+pq\int_1^\infty dt\,\frac{1}{t(q+pt)}=-q\log q-p\log p=h_2(p).
--   $$
--
--   This is inequality (6) of Theorem 1 in finite dimension, for all $p\in[0,1]$ and singular $B$ and $\sigma$; the infinite-dimensional case is reduced to it.
--
--   Differences from the source:
--   - generalization: display (16) is derived under the paragraph's assumptions $\sigma>0$, $B>0$, $0<p<1$ → the bound for every pair $0\le A\le B$ with $\operatorname{Tr}B=1$ (all $p\in[0,1]$, singular $B$ and $\sigma$); reason: the same paragraph extends (6) to singular $\sigma$ by the $\sigma_\eta$ limit, and p. 1 covers $p\in\{0,1\}$; the Lean statement specializes to (16) under $\sigma>0$
--   - encoding: $\int_0^1 dt$, $\int_1^\infty dt$ → set integrals over $(0,1]$ and $(1,\infty)$ with integrability conjoined; reason: endpoints are null sets; integrability rules out the junk value $0$ of a non-integrable integral
--   - encoding: $\log B$ on $\operatorname{supp}B$ (the commutator $[A,\log B]_{\mathrm{can}}$) → `cfc Real.log B`, equal to $\log B$ on $\operatorname{supp}B$ and $0$ on $\ker B$; reason: `Real.log 0 = 0`; since $A=A|_{\operatorname{supp}B}\oplus0$, the commutator is the canonical extension of p. 1
--   - encoding: $p=\operatorname{Tr}A$ → $p=\operatorname{Re}\operatorname{Tr}A$; reason: the trace of a positive semidefinite matrix is real
--   - encoding: $h_2$ with natural logarithm → `Real.binEntropy`; reason: same function, $h_2(0)=h_2(1)=0$
--   - encoding: trace norm $\|\cdot\|_1$ of a matrix → the published `WildeQIT.traceNorm` $\operatorname{Re}\operatorname{Tr}\sqrt{X^*X}$; reason: it is the sum of the singular values; same value on every matrix
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Eq. (16), finite-dimensional case of (6), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix MeasureTheory
open scoped ComplexOrder

namespace SharpQMix

/-- **Eq. (16)** (arXiv:2609.39814v1, p. 2), inequality (6) in finite dimension. Let `A, B` be
positive semidefinite matrices with `A ≤ B` and `Tr B = 1`, and `p = Tr A`. With `log B` taken on
`supp B` (and `0` on `ker B`), `‖[A, log B]‖₁ ≤ h₂(p)`. Moreover, for `0 < p < 1` and `q = 1 − p`,
the integral bound of (16) evaluates exactly:
`pq ∫₀¹ dt 1/(q+pt) + pq ∫₁^∞ dt 1/(t(q+pt)) = −q log q − p log p = h₂(p)`
(both integrands integrable). -/
theorem eq_16 {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (hB1 : B.trace = 1)
    (p : ℝ) (hp : A.trace.re = p) :
    WildeQIT.traceNorm (comm A (matLog B)) ≤ Real.binEntropy p ∧
    (0 < p → p < 1 →
      IntegrableOn (fun t : ℝ => 1 / ((1 - p) + p * t)) (Set.Ioc 0 1) ∧
      IntegrableOn (fun t : ℝ => 1 / (t * ((1 - p) + p * t))) (Set.Ioi 1) ∧
      p * (1 - p) * (∫ t in Set.Ioc (0 : ℝ) 1, 1 / ((1 - p) + p * t)) +
          p * (1 - p) * (∫ t in Set.Ioi (1 : ℝ), 1 / (t * ((1 - p) + p * t))) =
        -(1 - p) * Real.log (1 - p) - p * Real.log p ∧
      -(1 - p) * Real.log (1 - p) - p * Real.log p = Real.binEntropy p) := by sorry

end SharpQMix
