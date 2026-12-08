-- Prove2me | Theorems.hex_9b.hex_47.Thm_QCMIRecon_lemma_4
-- name    : QCMIRecon.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:27.066521+00:00
-- url     : https://prove2.me/theorems/9b47f596-dec2-579d-96b1-a47f9da0cf9d
-- title:
--   Lemma 4 — $\pi\le2^\lambda\sigma$ implies $S(\rho\|\pi)\ge S(\rho\|\sigma)-\lambda$
-- statement:
--   Let $\rho$ be a state and $\pi,\sigma$ positive semidefinite operators on the same finite-dimensional space, and $\lambda\in\mathbb R$. If $\pi\le2^\lambda\sigma$ in the Loewner order, then
--
--   $$
--   S(\rho\|\pi)\ge S(\rho\|\sigma)-\lambda .
--   $$
--
--   It follows from the operator monotonicity of the logarithm, and is the step from the operator inequality (10) to (12) in Proposition 3 and from (37) to (38) in Proposition 9.
--
--   Differences from the source:
--   - generalization: $\rho$, $\pi$, $\sigma$, $\lambda$ of unstated type (states in every use) → $\rho$ a state, $\pi$ and $\sigma$ positive semidefinite, $\lambda$ any real; reason: the lemma holds for positive semidefinite $\pi,\sigma$ by the same operator-monotonicity argument; taking $\pi,\sigma$ states gives the printed use
--   - encoding: $\pi\le2^\lambda\sigma$ → $2^\lambda\sigma-\pi$ positive semidefinite; reason: the Loewner order
--   - encoding: $S$ possibly $+\infty$, base unspecified → published `WildeQIT.QMemory.qRelEntropy`, base 2, in `EReal` with $+\infty-\lambda=+\infty$; reason: base 2 matches the factor $2^\lambda$; Lean convention
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Lemma 4, p. 4

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy

open Matrix
open scoped ComplexOrder

namespace QCMIRecon

/-- **Lemma 4** (arXiv:1411.4921v4, Lemma 4, p. 4). If `π ≤ 2^λ σ`, then
`S(ρ‖π) ≥ S(ρ‖σ) − λ`.

Here `ρ` is a state, `π` and `σ` are positive semidefinite operators on the same finite-dimensional
space, `λ` is any real number, `≤` is the Loewner order (`2^λ σ − π` positive semidefinite) and `S`
is the quantum relative entropy `WildeQIT.QMemory.qRelEntropy` (base 2, in `EReal`, `+∞` off
support, so that `+∞ − λ = +∞`). -/
theorem lemma_4 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ π σ : Matrix ι ι ℂ) (lam : ℝ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hπ : π.PosSemidef) (hσ : σ.PosSemidef)
    (hle : ((((2 : ℝ) ^ lam : ℝ) : ℂ) • σ - π).PosSemidef) :
    WildeQIT.QMemory.qRelEntropy ρ σ - (lam : EReal) ≤ WildeQIT.QMemory.qRelEntropy ρ π := by sorry

end QCMIRecon
