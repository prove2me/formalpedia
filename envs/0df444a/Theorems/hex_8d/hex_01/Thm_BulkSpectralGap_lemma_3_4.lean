-- Prove2me | Theorems.hex_8d.hex_01.Thm_BulkSpectralGap_lemma_3_4
-- name    : BulkSpectralGap.lemma_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:51.9447+00:00
-- url     : https://prove2.me/theorems/8d017743-1921-5002-9ffc-7d92e3006dcc
-- title:
--   Lemma 3.4 — nonhalting case: $\omega_A$ is a KMS ground state with bulk gap at least $4$ (for every input with $K_N\ge1$)
-- statement:
--   Let $r\ge1$ and let $h^{(1)}\in M_r(\mathbb C)$, $h^{(2)}\in M_{r^2}(\mathbb C)$ be Hermitian with
--   $$K_N=\sum_{i=1}^N h^{(1)}_i+\sum_{i=1}^{N-1}h^{(2)}_{i,i+1}\ \ge\ 1\qquad\text{for every }N\ge1.$$
--   Let $F=\{\tilde H_I\}$ be the chain of Eqs. (S58)-(S62) built from $h^{(1)},h^{(2)}$, and $\omega_A=\bigotimes|A\rangle$. Then $\omega_A$ is a KMS ground state of $F$, it satisfies
--   $$-i\,\omega_A\big(a^*\delta_F(a)\big)\ \ge\ 4\big(\omega_A(a^*a)-|\omega_A(a)|^2\big)\qquad\text{for all local }a,$$
--   and it has a locally non-degenerate bulk gap of at least $4$.
--
--   For the inputs $h^{(i)}(m)$ of [Bau+20], (S57) gives $K_N(m)\ge1$ for all $N$ when $M(m)$ does not halt, which is the paper's Lemma 3.4.
--
--   Differences from the source:
--   - generalization: the inputs $h^{(1)}(m),h^{(2)}(m)$ of [Bau+20] for a non-halting $m$ → every Hermitian pair with $r\ge1$ and $K_N\ge1$ for all $N\ge1$; reason: the proof uses only $K_N(m)\ge1$, which (S57) supplies for non-halting $m$
--   - generalization: conclusion: locally non-degenerate bulk gap at least $4$ (Definition 1.7) → also asserts Eq. (S13) with $\gamma=4$; reason: the proof establishes (S13) and concludes by Proposition 1.8 (pp. 29-30)
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Lemma 3.4, p. 29 (proof pp. 29-31)

import Mathlib
import Definitions.hex_fa.hex_78.Def_BulkSpectralGap_Construction
import Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian

open Matrix
open scoped ComplexOrder

namespace BulkSpectralGap

/-- **Lemma 3.4** (arXiv:2606.03836v5, p. 29; nonhalting case), for every input pair with
`K_N ≥ 1`. Let `r ≥ 1` and `h⁽¹⁾ ∈ M_r(ℂ)`, `h⁽²⁾ ∈ M_{r²}(ℂ)` be Hermitian with
`K_N = ∑_{i=1}^N h⁽¹⁾_i + ∑_{i=1}^{N−1} h⁽²⁾_{i,i+1} ≥ 1` for every `N ≥ 1` (what Eq. (S57) gives when
`M(m)` does not halt). Then the product state `ω_A` is a KMS ground state of the chain
`F = {H̃_I}` of Eqs. (S58)–(S62), satisfies Eq. (S13) with `γ = 4`, and has a locally
non-degenerate bulk gap of at least `4`. -/
theorem lemma_3_4 (r : ℕ) (hr : 1 ≤ r) (h₁ : Matrix (Fin r) (Fin r) ℂ)
    (h₂ : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) (hh₁ : h₁ᴴ = h₁) (hh₂ : h₂ᴴ = h₂)
    (hK : ∀ N : ℕ, 1 ≤ N → (KN h₁ h₂ N - 1).PosSemidef) :
    (constrDyn h₁ h₂).IsKMSGroundState omegaA ∧ (constrDyn h₁ h₂).GapIneq omegaA 4 ∧
      HasLocNondegGap (constrDyn h₁ h₂) omegaA 4 := by sorry

end BulkSpectralGap
