-- Prove2me | Theorems.hex_72.hex_73.Thm_HaagDuality2D_lemma_2_2_3
-- name    : HaagDuality2D.lemma_2_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:15.545202+00:00
-- url     : https://prove2.me/theorems/7273752b-33e0-59c4-92b5-bd0213340c74
-- title:
--   Lemma 2.2.3 — Assumption 2.2.1 implies $\pi(\mathcal A_{\Gamma^c})'=\pi(\mathcal A_\Gamma)''$
-- statement:
--   Let $\Gamma\subset\mathbb Z^2$ be an infinite connected subset (connected for nearest-neighbour steps). Assume Setting 2.1.2 and Assumption 2.2.1 for $\Gamma$: unit vectors $\Omega_N\in Q_{\Lambda_N}\mathcal H_N\subset Q_{\Gamma^{(L)}_N}\mathcal H^{(L)}_N\otimes Q_{\Gamma^{(R)}_N}\mathcal H^{(R)}_N$; $\omega_0$ is the unique frustration-free state for $\Phi$; $\mathbb R$-linear maps $S^{(1)}_\ell:(\mathcal A_{\Gamma^{(R)}_\ell})_h\to(\mathcal A_{\Gamma^{(R)}_{2\ell}})_h$, $S^{(2)}_\ell:(\mathcal A_{\Gamma^{(R)}_\ell})_h\to(\mathcal A_{\Gamma^{(L)}_{2\ell}})_h$; linear maps $\Theta_\ell:\mathcal A_{\Lambda_\ell}\to\mathcal A_{\Gamma^{(R)}_{2\ell}}$; and a bounded $f:\mathbb N^2\to[0,\infty)$ with $\lim_{s\to\infty}\limsup_{t\to\infty}f(t,s)=0$ satisfying
--   $$\big\|\big(iQ_{\Gamma^{(R)}_N}A-(Q_{\Gamma^{(R)}_N}S^{(1)}_\ell(A)+iQ_{\Gamma^{(L)}_N}S^{(2)}_\ell(A))\big)\Omega_N\big\|\le\|A\|f(N,\ell),\qquad(30)$$
--   $$\|Q_{\Gamma^{(L)}_N}B\Omega_N-\Theta_\ell(B)\Omega_N\|\le\|B\|f(N,\ell),\qquad(31)$$
--   $$\|Q_{\Gamma^{(R)}_N}-Q_{\Gamma^{(R)}_{3\ell}}Q_{(\Gamma^{(R)}_{2\ell})^c\cap\Gamma^{(R)}_N}\|(1+\|S^{(1)}_\ell\|)\le f(N,\ell),\quad \|Q_{\Gamma^{(L)}_N}-Q_{\Gamma^{(L)}_{3\ell}}Q_{(\Gamma^{(L)}_{2\ell})^c\cap\Gamma^{(L)}_N}\|(1+\|S^{(2)}_\ell\|)\le f(N,\ell).\qquad(32)$$
--   Then $\pi(\mathcal A_{\Gamma^c})'=\pi(\mathcal A_\Gamma)''$.
--
--   This is the finite-volume form of the sufficient condition, checked for tensor networks in Section 4.
--
--   Differences from the source:
--   - reading: (30)–(32) 'for all' $N,\ell$ (not defined when $N<3\ell$, the supports then exceeding $\Lambda_N$) → (30)–(32) for $N\ge3\ell$; reason: only $N\to\infty$ enters, and the supports of the operators in (30)–(32) lie in $\Lambda_N$ exactly when $N\ge3\ell$
--   - encoding: $\|S^{(i)}_\ell\|$ in (32) → a bound $C_i(\ell)\ge0$ with $\|S^{(i)}_\ell(A)\|\le C_i(\ell)\|A\|$ used in its place; reason: equivalent: $C_i(\ell)=\|S^{(i)}_\ell\|$ is admissible and any admissible $C_i(\ell)\ge\|S^{(i)}_\ell\|$
--   - encoding: $Q_\Lambda$, the spectral projection of $H_\Phi(\Lambda)$ corresponding to $0$ → the orthogonal projection onto $\ker H_\Phi(\Lambda)$; reason: $H_\Phi(\Lambda)\ge0$ is self-adjoint, so its spectral projection at $0$ is the kernel projection
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - generalization: site dimension $d\ge 2$ → any non-empty finite basis $\iota$ of the site space ($d\ge1$); reason: specializes to $d\ge2$
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 8, Lemma 2.2.3

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

namespace HaagDuality2D

/-- Lemma 2.2.3: in Setting 2.1.2, if `Γ ⊂ ℤ²` is infinite and connected and Assumption 2.2.1
holds for `Γ`, then `π(A_{Γᶜ})' = π(A_Γ)''` (Eq. (33)). -/
theorem lemma_2_2_3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω₀ : QLState ι) (π : QLRep ι ℋ) (Ω : ℋ) (Φ : Interaction ι)
    (hset : Setting212 ω₀ π Ω Φ) (Γ : Set Site) (hinf : Γ.Infinite) (hconn : IsLatticeConnected Γ)
    (hass : Assumption221 ω₀ Φ Γ) :
    commutant π Γᶜ = vN π Γ := by sorry

end HaagDuality2D
