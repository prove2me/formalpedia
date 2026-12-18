-- Prove2me | Theorems.hex_82.hex_b4.Thm_NatInvMeasMWU_theorem_4_1
-- name    : NatInvMeasMWU.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:53.68797+00:00
-- url     : https://prove2.me/theorems/82b4ff17-d99b-54ad-98b1-7c7e5442bd45
-- title:
--   Theorem 4.1 — a convergent subsequence of Birkhoff averages is the space average of an invariant measure on the ω-limit set
-- statement:
--   Let $X$ be a compact metric space with its Borel $\sigma$-algebra, $f:X\to X$ and $O:X\to\mathbb R$ continuous, and $x\in X$. If $\frac1{N_i}\sum_{k=0}^{N_i-1}O(f^k(x))\to y$ for some sequence $N_i\to\infty$ and $y\in\mathbb R$, then there is a Borel probability measure $\mu$ on $X$ with $\mu(\omega(x,f))=1$, $\int O\,d\mu=y$, and $\mu$ is $f$-invariant.
--
--   Differences from the source:
--   - reading: "a probability measure μ on the ω-limit ω(x,f)" → a Borel probability measure on X with μ(ω(x,f)) = 1; reason: ω(x,f) is closed, so the two notions coincide
--   - encoding: invariance μ(f⁻¹A) = μ(A) for every Borel A → Mathlib MeasurePreserving f μ μ (f measurable and map f μ = μ); reason: f is continuous, hence Borel measurable, so the measurability clause excludes nothing
-- source:
--   arXiv:2607.21805v1, Theorem 4.1, p. 5 (PDF 6)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace NatInvMeasMWU

/-- **Theorem 4.1** (arXiv:2607.21805v1, p. 5 (PDF 6)). Let `X` be a nonempty compact metric space
with its Borel σ-algebra, `f : X → X` continuous and `O : X → ℝ` continuous (Assumption 1), and
`x ∈ X`. If along some sequence `N_i → ∞` the time averages
`(1/N_i) ∑_{k=0}^{N_i − 1} O(f^k(x))` converge to `y ∈ ℝ`, then there is a Borel probability
measure `μ` on the ω-limit set `ω(x, f)` (that is, `μ(ω(x,f)) = 1`) with `∫ O dμ = y`, and `μ` is
`f`-invariant. -/
theorem theorem_4_1 {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → X) (hf : Continuous f) (O : X → ℝ) (hO : Continuous O) (x : X)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (y : ℝ)
    (hy : Tendsto (fun i : ℕ => timeAvg f O (N i) x) atTop (𝓝 y)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ (omegaLim f x) = 1 ∧
      ∫ z, O z ∂μ = y ∧ MeasurePreserving f μ μ := by sorry

end NatInvMeasMWU
