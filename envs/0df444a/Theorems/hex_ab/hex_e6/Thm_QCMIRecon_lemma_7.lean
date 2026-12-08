-- Prove2me | Theorems.hex_ab.hex_e6.Thm_QCMIRecon_lemma_7
-- name    : QCMIRecon.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:03.187627+00:00
-- url     : https://prove2.me/theorems/abe6493e-644e-5f27-bf86-bf5a9b64f786
-- title:
--   Lemma 7 — permutation-invariant $\rho_{X^nY^n}$ with $\rho_{X^n}=\tau_{X^n}$ is $\le n^{O(d_X^2d_Y^2)}\int\sigma^{\otimes n}\mu(d\sigma)$ (corrected: $n\ge2$)
-- statement:
--   There is an absolute constant $c$ such that the following holds for all finite-dimensional systems $X,Y$ and every $n\ge2$. There is a probability measure $\mu$ on states $\sigma_{XY}$ with $\sigma_X=\tau_X$ for each $\sigma$, depending on $X,Y,n$ but not on $\rho$, such that every state $\rho_{X^nY^n}$ with $\rho_{X^n}=\tau_{X^n}$ and $[\rho,P_{XY}(\pi)]=0$ for all $\pi\in S_n$ satisfies
--
--   $$
--   \rho_{X^nY^n}\le n^{c\,d_X^2d_Y^2}\int\sigma^{\otimes n}\,\mu(d\sigma)\qquad(23)
--   $$
--
--   in the Loewner order, where $d_X,d_Y$ are the dimensions. Here $\mu$ is a finite convex combination $\sum_iw_i\delta_{\sigma_i}$.
--
--   The printed exponent $d_X^2d_Y^2+d_X$ of the proof's last display is not part of the statement; the printed final arithmetic is flawed, but the Weyl dimension formula gives $(n+1)^{3d_X^2d_Y^2}\le n^{5d_X^2d_Y^2}$ for $n\ge2$.
--
--   Differences from the source:
--   - correction: every $n$ (the statement has no lower bound on $n$) → $n\ge2$; reason: at $n=1$ every factor $n^{O(\cdot)}$ equals 1 and $\rho\le\int\sigma\,\mu(d\sigma)$ with equal traces forces equality, so one $\mu$ cannot serve two different states: e.g. $d_X=1$, $d_Y=2$, $\rho=|0\rangle\langle0|$ and $\rho=|1\rangle\langle1|$ both satisfy the hypotheses; for $n\ge2$ the bound holds (see DISPROOF.md)
--   - reading: $n^{O(d_X^2d_Y^2)}$ → $n^{c\,d_X^2d_Y^2}$ with $c\in\mathbb N$ chosen before $X$, $Y$, $n$ (absolute); reason: the meaning of $O(\cdot)$ in an exponent: one constant for all dimensions and $n$
--   - reading: a measure $\mu$ over states → a probability measure; reason: with an arbitrary finite measure the factor could be absorbed and the lemma would be vacuous; the proof's $\mu$ is a probability measure (an average over isometries)
--   - encoding: $\int\sigma^{\otimes n}\mu(d\sigma)$ for a probability measure $\mu$ on states with $\sigma_X=\tau_X$ → $\sum_iw_i\sigma_i^{\otimes n}$ with $w_i\ge0$, $\sum_iw_i=1$, each $\sigma_i$ a state with $\sigma_{i,X}=\tau_X$; reason: in finite dimension the integral lies in the convex hull of the compact set $\{\sigma^{\otimes n}\}$, so Carathéodory gives a finite combination, and a finite combination is a discrete probability measure; the two forms are equivalent
--   - encoding: systems of nonzero dimension → `[Nonempty X]`, `[Nonempty Y]`; reason: the paper's systems are Hilbert spaces with states; this only excludes zero-dimensional systems, which carry no state
--   - encoding: $\rho_{X^nY^n}$ on $(XY)^{\otimes n}$, $[\rho,P_{XY}(\pi)]=0$, $\rho_{X^n}$ → a matrix on `Fin n → X × Y` with $\rho P=P\rho$; the $X^n$ marginal taken after the canonical regrouping to $X^nY^n$; reason: Lean convention; same instances
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Lemma 7, p. 4

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_5c.hex_ba.Def_QCMIRecon_TensorPower

open Matrix
open scoped ComplexOrder

namespace QCMIRecon

/-- **Lemma 7** (arXiv:1411.4921v4, Lemma 7, Eq. (23), p. 4; corrected: `n ≥ 2`). Suppose
`ρ_{X^nY^n}` satisfies `ρ_{X^n} = τ_{X^n}` and `[ρ, P_XY(π)] = 0` for all `π ∈ S_n`. Then there exists
a measure `µ` over states `σ_XY` (independent of `ρ`) with each `σ_X = τ_X` and
`ρ_{X^nY^n} ≤ n^{O(d_X² d_Y²)} ∫ σ^{⊗n} µ(dσ)`.

Reading: the `O(·)` is an absolute constant `c` (chosen before `X`, `Y`, `n`); `µ` is a probability
measure, written as a finite convex combination `Σ_i w_i δ_{σ_i}` (equivalent in finite dimension by
Carathéodory's theorem); `µ` depends on `X`, `Y`, `n` but not on `ρ`; `≤` is the Loewner order;
`ρ` lives on `(XY)^{⊗n}` (basis `Fin n → X × Y`) and its `X^n` marginal is taken after regrouping
to `X^n Y^n`. The statement is false at `n = 1` (factor `1`), so `n ≥ 2`. -/
theorem lemma_7 :
    ∃ c : ℕ, ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
        [Nonempty Y] (n : ℕ),
      2 ≤ n →
      ∃ (m : ℕ) (w : Fin m → ℝ) (σ : Fin m → Matrix (X × Y) (X × Y) ℂ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        (∀ i, QAlgorithms.IsDensityMatrix (σ i) ∧ WildeQIT.partialTraceRight (σ i) = maxMixed X) ∧
        ∀ ρ : Matrix (Fin n → X × Y) (Fin n → X × Y) ℂ,
          QAlgorithms.IsDensityMatrix ρ →
          (∀ π : Equiv.Perm (Fin n),
            ρ * OptimalSpectrum.Entangled.permOp π = OptimalSpectrum.Entangled.permOp π * ρ) →
          WildeQIT.partialTraceRight (ρ.reindex (regroup2 n X Y) (regroup2 n X Y)) =
            maxMixed (Fin n → X) →
          ((((n : ℝ) ^ (c * Fintype.card X ^ 2 * Fintype.card Y ^ 2) : ℝ) : ℂ) •
              ∑ i, (w i : ℂ) • ShadowTomography.UpperBound.tensorPow (σ i) n - ρ).PosSemidef := by sorry

end QCMIRecon
