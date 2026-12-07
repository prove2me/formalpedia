-- Prove2me | Theorems.hex_be.hex_12.Thm_BulkSpectralGap_proposition_1_10
-- name    : BulkSpectralGap.proposition_1_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:15.830248+00:00
-- url     : https://prove2.me/theorems/be121f1f-1d01-52af-bb34-79347789ce24
-- title:
--   Proposition 1.10 — non-pure KMS ground states are locally degenerate
-- statement:
--   Let $\omega$ be a KMS ground state of the dynamical system of a finite-range interaction. If $\omega$ is not pure, then:
--
--   1. its bulk Hamiltonian is locally degenerate, $\ker H_\omega\neq\operatorname{span}\{\Omega_\omega\}$;
--   2. Eq. (S13) holds for all $a$ with a parameter $\gamma\ge0$ only when $\gamma=0$.
--
--   So only pure KMS ground states can carry a positive locally non-degenerate bulk gap.
--
--   Differences from the source:
--   - generalization: the lattice $\mathbb Z^D$ with $\Lambda(L)=\{-L,\dots,L\}^D$ and $\operatorname{diam}(S)\le l$ in the lattice metric → any site set with an $\mathbb N$-valued pseudometric whose closed balls about a fixed site are the regions $\Lambda(L)$, and $\operatorname{diam}(S)\le l$ in that metric; reason: Remark 2.6: the arguments use only this structure; $\mathbb Z^D$ with the sup-distance is an instance with the same $\Lambda(L)$, and a diameter bound $l$ in the $\ell^1$ lattice metric implies the same bound for the sup-distance
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
--   - reading: “Eq. (S13) holds for all $a$ only when $\gamma=0$” → for every $\gamma\ge0$, (S13) for all $a$ implies $\gamma=0$; reason: gap parameters range over $\gamma\ge0$ (p. 16); for $\gamma<0$ (S13) holds for every KMS ground state
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Proposition 1.10, p. 15 (proof pp. 15-16)

import Mathlib
import Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian

namespace BulkSpectralGap

/-- **Proposition 1.10** (arXiv:2606.03836v5, p. 15). Let `ω` be a KMS ground state of a dynamical
system induced by a finite-range interaction. If `ω` is not pure, then its bulk Hamiltonian
`H_ω` is locally degenerate (`ker H_ω ≠ span{Ω_ω}`), and Eq. (S13) holds for all `a` only when
`γ = 0`. -/
theorem proposition_1_10 {V Q : Type} [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (D : Dyn V Q) (hD : D.IsValid) (ω : Functional V Q) (hω : D.IsKMSGroundState ω)
    (hpure : ¬ ω.IsPure) :
    IsLocallyDegenerate D ω ∧ ∀ γ : ℝ, 0 ≤ γ → D.GapIneq ω γ → γ = 0 := by sorry

end BulkSpectralGap
