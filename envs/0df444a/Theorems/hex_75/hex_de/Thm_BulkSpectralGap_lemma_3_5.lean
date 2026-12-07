-- Prove2me | Theorems.hex_75.hex_de.Thm_BulkSpectralGap_lemma_3_5
-- name    : BulkSpectralGap.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:52.401205+00:00
-- url     : https://prove2.me/theorems/75de3125-51f1-5d21-b98b-98e1bd16b52c
-- title:
--   Lemma 3.5 — halting case: every KMS ground state has $\omega(P^A_i)=0$ (for every input with $\lambda_0(K_N)<-4$)
-- statement:
--   Let $h^{(1)}\in M_r(\mathbb C)$, $h^{(2)}\in M_{r^2}(\mathbb C)$ be Hermitian and suppose $\lambda_0(K_N)<-4$ for some $N\ge1$, where $K_N=\sum_{i=1}^N h^{(1)}_i+\sum_{i=1}^{N-1}h^{(2)}_{i,i+1}$. Let $F=\{\tilde H_I\}$ be the chain of Eqs. (S58)-(S62) built from $h^{(1)},h^{(2)}$. Then every KMS ground state $\omega$ of $F$ satisfies
--   $$\omega(P^A_i)=0\qquad\text{for every }i\in\mathbb Z.$$
--
--   For the inputs $h^{(i)}(m)$ of [Bau+20], (S57) gives $\lambda_0(K_N(m))\to-\infty$ when $M(m)$ halts, so some $N$ has $\lambda_0(K_N(m))<-4$; this is the paper's Lemma 3.5.
--
--   Differences from the source:
--   - generalization: the inputs $h^{(1)}(m),h^{(2)}(m)$ of [Bau+20] for a halting $m$ → every Hermitian pair with $\lambda_0(K_N)<-4$ for some $N\ge1$; reason: the proof fixes one $N$ with $E_N=\lambda_0(K_N)<-4$ (p. 31), which (S57) supplies for halting $m$
--   - encoding: $\lambda_0(K_N)<-4$ → $K_N+4\cdot1$ is not positive semidefinite; reason: equivalent for Hermitian $K_N$
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Lemma 3.5, p. 31 (proof pp. 31-34)

import Mathlib
import Definitions.hex_fa.hex_78.Def_BulkSpectralGap_Construction

open Matrix
open scoped ComplexOrder

namespace BulkSpectralGap

/-- **Lemma 3.5** (arXiv:2606.03836v5, p. 31; halting case), for every input pair with
`λ₀(K_N) < −4` for some `N`. Let `h⁽¹⁾ ∈ M_r(ℂ)`, `h⁽²⁾ ∈ M_{r²}(ℂ)` be Hermitian and suppose
`λ₀(K_N) < −4` for some `N ≥ 1` (what Eq. (S57) gives when `M(m)` halts). Then every KMS ground
state `ω` of the chain `F = {H̃_I}` of Eqs. (S58)–(S62) satisfies `ω(P^A_i) = 0` for every
`i ∈ ℤ`. -/
theorem lemma_3_5 (r : ℕ) (h₁ : Matrix (Fin r) (Fin r) ℂ)
    (h₂ : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) (hh₁ : h₁ᴴ = h₁) (hh₂ : h₂ᴴ = h₂)
    (hK : ∃ N : ℕ, 1 ≤ N ∧ ¬ (KN h₁ h₂ N + (4 : ℂ) • (1 : Obs (Fin r) _)).PosSemidef) :
    ∀ ω : Functional ℤ (Site r), (constrDyn h₁ h₂).IsKMSGroundState ω →
      ∀ i : ℤ, ω.eval (projAAt i) = 0 := by sorry

end BulkSpectralGap
