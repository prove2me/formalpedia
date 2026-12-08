-- Prove2me | Theorems.hex_8b.hex_a6.Thm_HHWYDecoupling_theorem_I
-- name    : HHWYDecoupling.theorem_I
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:56.543103+00:00
-- url     : https://prove2.me/theorems/8ba6d920-442a-52e6-9e96-0326d3c6722a
-- title:
--   Theorem I (Quantum channel coding theorem) — every $0\le Q<I_c(\phi,\mathcal N)$ is achievable for entanglement generation
-- statement:
--   Let $\mathcal N^{A'\to B}$ be a quantum channel between finite-dimensional spaces, given by any Stinespring extension $V_{\mathcal N}:A'\to B\otimes E$, and let $\phi^{A'}$ be a density matrix. Every real $Q$ with
--   $$0\le Q<I_c(\phi,\mathcal N)=H(B)_{V(\phi)}-H(E)_{V(\phi)}$$
--   (base-2 von Neumann entropies of the marginals of $V_{\mathcal N}\phi V_{\mathcal N}^\dagger$) is an achievable rate for entanglement generation over $\mathcal N$. That is, there are $\epsilon_n\to0$ and, for every $n\ge1$, a $(Q,n,\epsilon_n)$ code: a unit vector $|\Psi\rangle^{RA'^n}$ with $\dim R=\lceil2^{nQ}\rceil$ and a decoding channel $\mathcal D^{B^n\to\hat R}$ with
--   $$\big\langle\Phi\big|(1^R\otimes\mathcal D\circ\mathcal N^{\otimes n})(\Psi^{RA'^n})\big|\Phi\big\rangle\ge1-\epsilon_n.$$
--
--   Differences from the source:
--   - encoding: a channel $\mathcal N^{A'\to B}$ and $I_c(\phi,\mathcal N)$ computed from any Stinespring extension → every isometry $V_{\mathcal N}:A'\to B\otimes E$ with finite $E$; $\mathcal N$ and $I_c$ are computed from it; reason: p. 2: every channel has such an extension; quantifying over all of them covers every channel and every choice of extension
--   - reading: $|R|=2^{nQ}$ → $\dim R=\lceil2^{nQ}\rceil$; reason: $2^{nQ}$ is not an integer in general; the ceiling is the strongest standard reading
--   - reading: a sequence of $(Q,n,\epsilon_n)$ codes with $\epsilon_n\to0$ → a $(Q,n,\epsilon_n)$ code for every $n\ge1$, with $\epsilon_n\to0$; reason: the strongest reading of 'sequence'; the proof (p. 8) gives codes for all sufficiently large $n$, and small $n$ are covered by $\epsilon_n=1$
--   - encoding: decoding channel $\mathcal D^{B^n\to\hat R}$ → a Stinespring isometry $W:B^n\to\hat R\otimes\mathbb C^m$ for some $m$, $\mathcal D=\mathrm{Tr}_{\mathbb C^m}W(\cdot)W^\dagger$; reason: p. 2: a linear map is a channel iff it has a Stinespring extension; every finite environment is $\mathbb C^m$; same decoders
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Theorem I, p. 3

import Mathlib
import Definitions.hex_c0.hex_00.Def_HHWYDecoupling_Code

open Matrix

namespace HHWYDecoupling

/-- **Theorem I (Quantum channel coding theorem)**, arXiv:quant-ph/0702005v2, p. 3. Let
`N^{A′→B}` be a channel, given by any Stinespring extension `V_N : A′ → B ⊗ E` (finite-dimensional
`A′, B, E`), and `ϕ^{A′}` a density matrix. Every `0 ≤ Q < I_c(ϕ, N) = H(B) − H(E)` (entropies in
bits of `V_N ϕ V_N†`) is an achievable rate for entanglement generation over `N`: there are
`ε_n → 0` and, for every `n ≥ 1`, a `(Q, n, ε_n)` code with `dim R = ⌈2^{nQ}⌉`. -/
theorem theorem_I {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (VN : Matrix (β × ε) α ℂ) (hVN : IsIsometry VN)
    (ϕ : Matrix α α ℂ) (hϕ : QAlgorithms.IsDensityMatrix ϕ)
    (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ : Q < coherentInfo VN ϕ) :
    IsAchievableRate VN Q := by sorry

end HHWYDecoupling
