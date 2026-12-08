-- Prove2me | Theorems.hex_af.hex_7c.Thm_HHWYDecoupling_lemma_3_2
-- name    : HHWYDecoupling.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:35.627252+00:00
-- url     : https://prove2.me/theorems/af7c4442-0e24-5234-81de-de113f4f6a55
-- title:
--   Lemma 3.2 — if $\mathbb E V^\dagger V\le1$ then $\mathbb E\|VXV^\dagger\|_1\le\|X\|_1$ for every Hermitian $X$
-- statement:
--   Let $V$ be a random linear operator $H\to K$ between finite-dimensional spaces, i.e. a random variable on a probability space $(\Omega,\mu)$ with measurable entries. Suppose $\mathbb E[V^\dagger V]$ exists (entrywise integrable) and $\mathbb E[V^\dagger V]\le1$ in the Loewner order. Then every Hermitian $X$ on $H$ satisfies
--   $$\mathbb E\,\|VXV^\dagger\|_1\le\|X\|_1,$$
--   and $\|VXV^\dagger\|_1$ is integrable.
--
--   Differences from the source:
--   - generalization: $V$ a random linear operator on a finite dimensional space → $V:H\to K$ between two finite-dimensional spaces; reason: the proof (p. 12) never uses $H=K$; $K=H$ gives the paper's lemma, and the proof of Theorem I applies it with $V:A^n\to R\subseteq A^n$
--   - encoding: random linear operator with $\mathbb E V^\dagger V\le1$ → a map $\Omega\to$ matrices with a.e.-strongly measurable entries on a probability space, $V^\dagger V$ entrywise integrable, $1-\mathbb E[V^\dagger V]$ positive semidefinite; reason: the hypothesis presupposes the expectation exists; Bochner integrals
--   - encoding: $\mathbb E\|VXV^\dagger\|_1\le\|X\|_1$ → integrability of $\|VXV^\dagger\|_1$ and the bound on its integral; reason: $\|VXV^\dagger\|_1\le\|X\|\,\mathrm{Tr}\,V^\dagger V$ is integrable; asserting it rules out Lean's junk value $0$
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Lemma 3.2, p. 8

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix MeasureTheory
open scoped ComplexOrder

namespace HHWYDecoupling

/-- **Lemma 3.2**, arXiv:quant-ph/0702005v2, p. 8. Let `V` be a random linear operator `H → K`
between finite-dimensional spaces (a random variable on a probability space `(Ω, μ)`) for which
`E[V†V] ≤ 1` in the Loewner order (the expectation existing entrywise). Then every Hermitian `X`
on `H` satisfies `E‖V X V†‖₁ ≤ ‖X‖₁` (and `‖V X V†‖₁` is integrable). -/
theorem lemma_3_2 {κ η Ω : Type} [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → Matrix κ η ℂ)
    (hVmeas : ∀ i j, AEStronglyMeasurable (fun ω => V ω i j) μ)
    (hVint : ∀ i j, Integrable (fun ω => ((V ω)ᴴ * V ω) i j) μ)
    (hVle : (1 - Matrix.of fun i j => ∫ ω, ((V ω)ᴴ * V ω) i j ∂μ).PosSemidef)
    (X : Matrix η η ℂ) (hX : X.IsHermitian) :
    Integrable (fun ω => WildeQIT.traceNorm (V ω * X * (V ω)ᴴ)) μ ∧
      ∫ ω, WildeQIT.traceNorm (V ω * X * (V ω)ᴴ) ∂μ ≤ WildeQIT.traceNorm X := by sorry

end HHWYDecoupling
