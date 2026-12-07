-- Prove2me | Theorems.hex_7f.hex_a1.Thm_SharpQMix_lemma_1
-- name    : SharpQMix.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:42.104486+00:00
-- url     : https://prove2.me/theorems/7fa16199-7d17-51a1-843b-353ab3f224f3
-- title:
--   Lemma 1 — $\|[\tau,T]\|_1\le 2\sqrt{\langle T^2\rangle_\tau-\langle T\rangle_\tau^2}\le\|T\|$
-- statement:
--   Let $\mathcal H$ be a separable complex Hilbert space, let $\tau\in\mathcal S_1(\mathcal H)$ be positive with $\operatorname{Tr}\tau=1$, and let $T\in\mathcal B(\mathcal H)$ be positive. Write $\langle X\rangle_\tau=\operatorname{Tr}(\tau X)$. Then
--
--   $$
--   \|[\tau,T]\|_1\le 2\sqrt{\langle T^2\rangle_\tau-\langle T\rangle_\tau^2}\le\|T\|.
--   $$
--
--   Applied to a density matrix and a projection, it bounds each commutator in the integral representation (8) by $1$; this is one of the only two inequalities in the proof of the main theorem.
--
--   Differences from the source:
--   - encoding: $\operatorname{Tr}\tau=1$ (resp. $\operatorname{Tr}A=p$, $\operatorname{Tr}B=1$) for positive trace-class operators → $\|\tau\|_1=1$ (resp. $\|A\|_1=p$, $\|B\|_1=1$) with the published Schatten 1-norm; reason: for a positive trace-class operator the trace equals the trace norm
--   - encoding: $\langle X\rangle_\tau=\operatorname{Tr}(\tau X)$ → real part of $\sum_i\langle f_i,\tau Xf_i\rangle$ in an arbitrary Hilbert basis $(f_i)$ of $\mathcal H$, for every such basis; reason: for trace-class $\tau X$ the sum converges absolutely and does not depend on the basis; $\langle T\rangle_\tau,\langle T^2\rangle_\tau$ are real since $T\ge0$
--   - encoding: $\|[\tau,T]\|_1$ → the published Schatten 1-norm with values in $[0,\infty]$, compared with $2\sqrt{\cdot}$ embedded in $[0,\infty]$; reason: a finite bound also asserts that $[\tau,T]$ has finite trace norm, as in the source
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Lemma 1, p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_10.hex_e8.Def_SharpQMix_Operator

open scoped InnerProductSpace
open TeschlQM.TraceClass

namespace SharpQMix

/-- **Lemma 1** (arXiv:2609.39814v1, Eq. (14), p. 2). Let `τ ∈ S₁(H)` be positive with `Tr τ = 1`
(for positive `τ`, `Tr τ = ‖τ‖₁`) and let `T ∈ B(H)` be positive, on a separable complex Hilbert
space `H`. With `⟨X⟩_τ = Tr(τ X)` computed in any Hilbert basis `e` of `H`,
`‖[τ, T]‖₁ ≤ 2 √(⟨T²⟩_τ − ⟨T⟩_τ²) ≤ ‖T‖`. -/
theorem lemma_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (τ T : H →L[ℂ] H) (hτ : τ.IsPositive) (hτS1 : IsTraceClass τ) (hτtr : schattenNorm 1 τ = 1)
    (hT : T.IsPositive) {ι : Type*} (e : HilbertBasis ι ℂ H) :
    schattenNorm 1 (τ * T - T * τ) ≤
        ENNReal.ofReal (2 * Real.sqrt ((traceIn e (τ * (T * T))).re - (traceIn e (τ * T)).re ^ 2)) ∧
      2 * Real.sqrt ((traceIn e (τ * (T * T))).re - (traceIn e (τ * T)).re ^ 2) ≤ ‖T‖ := by sorry

end SharpQMix
