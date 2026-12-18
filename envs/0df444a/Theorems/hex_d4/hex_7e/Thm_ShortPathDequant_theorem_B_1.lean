-- Prove2me | Theorems.hex_d4.hex_7e.Thm_ShortPathDequant_theorem_B_1
-- name    : ShortPathDequant.theorem_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:29.067751+00:00
-- url     : https://prove2.me/theorems/d47e5c0f-e4ee-5c96-aa6d-b6a787f6ca99
-- title:
--   Generic ranking-based reduction (corrected: the running-time clause assumes every region has size at most $M$)
-- statement:
--   Let $\Omega$ be a finite search space and $H:\Omega\to\mathbb R$. Let $S\subseteq T\subseteq\Omega$ and parameters $s,t,M,\tau$ satisfy:
--
--   1. $S\subseteq\{x:H(x)\le\tau\}\subseteq T$;
--   2. for every $x\in S$ the region $N(x)\subseteq\Omega$ contains an optimum point of $H$;
--   3. $|S|\ge s>0$ and $|T|\le t$.
--
--   Let $\delta\in(0,1/2)$, $N=\lceil(|\Omega|/s)\ln(2/\delta)\rceil$ and $K=\min\{N,\lceil(2/\delta)Nt/|\Omega|\rceil\}$. The algorithm samples $N$ independent uniform points of $\Omega$, retains $K$ sampled points of smallest $H$-value (with arbitrary tie-breaking), exhaustively searches the region of each retained point, and outputs a point of minimum $H$-value among all examined points. With probability at least $1-\delta$ it outputs an optimum point, whatever the tie-breaking. If moreover every region $N(x)$, $x\in\Omega$, has size at most $M$, then on every run its running time is at most $N+KM$ steps: $N$ evaluations of $H$ and at most $KM$ examined points.
--
--   The ranking step replaces the explicit threshold test, which would need $H_{\min}$. This removes the known-optimum assumption in the given-$(\gamma,\eta)$ regime.
--
--   Differences from the source:
--   - correction: for every x ∈ S, a region N(x) of size at most M → the success clause keeps hypothesis 2 as printed (containment of an optimum for x ∈ S, no size bound); the running-time clause assumes |N(x)| ≤ M for every x ∈ Ω; reason: the algorithm searches the region of every retained point, and retained points need not lie in S, so the running time O(N·poly + KM·poly) is false without it (regions of size |Ω| outside S give time N + K|Ω|); see DISPROOF.md
--   - generalization: O(N·poly(n) + KM·poly(n)) → at most N·poly(n) + KM·poly(n) (constant 1); reason: the proof gives constant 1; the explicit bound implies the O-bound
--   - encoding: parameters s, t with |S| ≥ s, N = ⌈(|Ω|/s) ln(2/δ)⌉ → 0 < s; reason: N is undefined for s ≤ 0; s ≤ |S| with S ≠ ∅ is the meaningful case
--   - encoding: running time of a (randomized) algorithm → number of elementary steps of the explicit algorithm (one per evaluation of H with its test, one per enumerated point), defined on the random samples; reason: Lean has no machine model; under the standing poly(n) encoding assumption one step costs poly(n) time, absorbed by 2^{o(n)}
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem B.1, p. 34 (PDF 36)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem B.1** (Generic ranking-based reduction; corrected: the running-time clause assumes
every search region, not only those of points of `S`, has size at most `M`), arXiv:2604.12131v1,
p. 34 (PDF 36).

`Ω` is the finite type `α`, `H : α → ℝ`, `S ⊆ T ⊆ α`, and `s, t, M, τ` are parameters with
1. `S ⊆ {x : H(x) ≤ τ} ⊆ T`;
2. for every `x ∈ S` the region `N(x)` contains an optimum point of `H`;
3. `|S| ≥ s > 0` and `|T| ≤ t`.
For `δ ∈ (0, 1/2)`, `N = ⌈(|Ω|/s) ln(2/δ)⌉` and `K = min{N, ⌈(2/δ) N t/|Ω|⌉}`, the algorithm that
samples `N` independent uniform points of `Ω`, retains `K` sampled points of smallest `H`-value
(any tie-breaking), searches the region of each retained point and outputs a point of minimum
`H`-value among all examined points outputs an optimum point with probability at least `1 − δ`
(under hypotheses 1–3 as printed). If moreover every region has size at most `M`, its running
time is at most `N + K M` steps on every run (`N` evaluations of `H`, `K M` examined points). -/
theorem theorem_B_1 {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (H : α → ℝ) (S T : Finset α) (s t M τ : ℝ) (region : α → Finset α)
    (h1S : ∀ x ∈ S, H x ≤ τ) (h1T : ∀ x, H x ≤ τ → x ∈ T)
    (h2 : ∀ x ∈ S, ∃ y ∈ region x, ∀ x', H y ≤ H x')
    (hs0 : 0 < s) (hs : s ≤ S.card) (ht : (T.card : ℝ) ≤ t)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → α) (hZ : IsUniformSource P Z) :
    let N : ℕ := ⌈((Fintype.card α : ℝ) / s) * Real.log (2 / δ)⌉₊
    let K : ℕ := min N ⌈(2 / δ) * N * t / (Fintype.card α : ℝ)⌉₊
    1 - δ ≤ P.real {ω | ∀ R : Finset ℕ, IsKSmallest H (fun j => Z j ω) N K R →
        rankOutputsOptimum H (fun j => Z j ω) N region R} ∧
      ((∀ x, ((region x).card : ℝ) ≤ M) → ∀ (z : ℕ → α) (R : Finset ℕ), IsKSmallest H z N K R →
        (rankCost z N region R : ℝ) ≤ N + K * M) := by sorry

end ShortPathDequant
