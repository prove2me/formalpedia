-- Prove2me | Theorems.hex_9f.hex_8b.Thm_DecCosetMoE_lemma_11
-- name    : DecCosetMoE.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:16.658635+00:00
-- url     : https://prove2.me/theorems/9f8b1241-5c35-5450-8bd6-89a2f11000d5
-- title:
--   Lemma 11 (General class of unclonable indistinguishable encryption schemes)
-- statement:
--   Let $\ell\in\mathbb N$, $K$ a finite key set and $\{\Theta_k\}_{k\in K}$ Hermitian operators on $(\mathbb C^2)^{\otimes\ell}$ with $\mathrm{tr}\Theta_k=0$, $\Theta_k^2=I$, $\mathrm{tr}[\Theta_k\Theta_{k'}]=N\delta_{kk'}$, $N=2^\ell$. For every probability distribution $P=\{p_k\}$ on $K$, the scheme $k\leftarrow P$, $\mathrm{Enc}(k,m)=\frac1N(I+(-1)^m\Theta_k)$, $\mathrm{Dec}=(\frac{I+\Theta_k}2,\frac{I-\Theta_k}2)$ is $\frac12\sqrt{N\,\mathrm{Col}(P)}$-unclonable indistinguishable, $\mathrm{Col}(P)=\sum_kp_k^2$: every adversary of Definition 9 wins with probability at most $\frac12+\frac12\sqrt{N\,\mathrm{Col}(P)}$.
--
--   Differences from the source:
--   - encoding: arbitrary finite-dimensional Hilbert spaces H_B, H_C → ℂ^{dB}, ℂ^{dC} for arbitrary dB, dC (index types Fin dB, Fin dC); reason: every finite-dimensional space is isomorphic to some ℂ^d; no instance changes
--   - reading: "Suppose for every ℓ ∈ N there exists a set of keys K and operators …, then for any distribution P" → for a fixed ℓ, a finite key set K and operators with the three properties, for every distribution P on K; reason: the hypothesis is used for the fixed ℓ of the scheme; orthogonality forces |K| ≤ 4^ℓ − 1
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 11, p. 63

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Lemma 11 (General class of unclonable indistinguishable encryption schemes)**
(arXiv:2608.18841v2, Lemma 11, pp. 63–64). Let `ℓ ∈ ℕ`, let `K` be a key set and `{Θ_k}_{k∈K}`
Hermitian operators on `(ℂ²)^{⊗ℓ}` with `tr Θ_k = 0`, `Θ_k² = I` and `tr[Θ_k Θ_{k'}] = N δ_{k,k'}`,
`N = 2^ℓ`. Then for every probability distribution `P = {p_k}` on `K`, the scheme
`GenKey: k ← P`, `Enc(k, m) = (1/N)(I + (−1)^m Θ_k)`, `Dec(k, ·) = ((I+Θ_k)/2, (I−Θ_k)/2)` satisfies
`(1/2)·√(N·Col(P))`-unclonable indistinguishability, `Col(P) = Σ_k p_k²`: every adversary of
Definition 9 wins with probability at most `1/2 + (1/2)√(N·Col(P))`. -/
theorem lemma_11 (ℓ : ℕ) {K : Type} [Fintype K] [DecidableEq K]
    (Θ : K → Matrix (F2V ℓ) (F2V ℓ) ℂ) (hΘ : IsPauliLikeFamily Θ)
    (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    UISecure (opFamilyScheme Θ p) ((1 / 2) * Real.sqrt ((2 : ℝ) ^ ℓ * colP p)) := by sorry

end DecCosetMoE
