-- Prove2me | Theorems.hex_94.hex_47.Thm_CumulantFermion_lemma_3_10
-- name    : CumulantFermion.lemma_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:46.027596+00:00
-- url     : https://prove2.me/theorems/9447ca52-b552-5167-b1e4-d7c5312fda0e
-- title:
--   Lemma 3.10 — $\partial_\lambda\log\mathrm{Tr}(e^{-\beta(H+\lambda O)})|_{\lambda=0}=-\frac{\beta}{Z}\mathrm{Tr}(Oe^{-\beta H})$
-- statement:
--   For a Hermitian operator $H$ on the Fock space, any operator $O$ and $\beta\ge0$, the function $\lambda\mapsto\log\mathrm{Tr}\,e^{-\beta(H+\lambda O)}$ ($\lambda$ real) has derivative $-\frac{\beta}{Z}\mathrm{Tr}(Oe^{-\beta H})$ at $\lambda=0$, $Z=\mathrm{Tr}\,e^{-\beta H}$.
--
--   Differences from the source:
--   - generalization: H the Hamiltonian H₀ + V of Section 2 → any Hermitian operator H on the Fock space; reason: the proof (Duhamel and cyclicity) uses only that Z = Tr e^{−βH} > 0; H₀ + V with V Hermitian is a special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - encoding: log of Tr e^{−β(H+λO)} (complex when O is not Hermitian) → Complex.log, λ real, HasDerivAt at 0; reason: near λ = 0 the trace is close to Z > 0, where Complex.log is analytic
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.10, p. 30

import Definitions.hex_4f.hex_a1.Def_CumulantFermion_Fock

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 3.10.** For a Hermitian Hamiltonian `H` on the Fock space, any operator `O` and `β ≥ 0`,
`∂/∂λ log Tr(e^{−β(H+λO)})|_{λ=0} = −(β/Z) Tr(O e^{−βH})`, `Z = Tr e^{−βH}`
(arXiv:2512.12010v2, Lemma 3.10, Eq. (33), p. 30). -/
theorem lemma_3_10 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (H O : Op Ω) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) :
    HasDerivAt (fun lam : ℝ => Complex.log (partFn β (H + (lam : ℂ) • O)))
      (-(β : ℂ) * (O * NormedSpace.exp (-(β : ℂ) • H)).trace / partFn β H) 0 := by sorry

end CumulantFermion
