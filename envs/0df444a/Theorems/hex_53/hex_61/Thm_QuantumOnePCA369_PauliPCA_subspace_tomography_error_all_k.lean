-- Prove2me | Theorems.hex_53.hex_61.Thm_QuantumOnePCA369_PauliPCA_subspace_tomography_error_all_k
-- name    : QuantumOnePCA369.PauliPCA.subspace_tomography_error_all_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:45.896639+00:00
-- url     : https://prove2.me/theorems/5361affe-fcdf-5b5e-935b-759c7e79c4b9
-- title:
--   Lemma 3.7 for every $k\ge1$
-- statement:
--   There is a constant $C>0$ such that for every $k\ge1$ the conclusions of Lemma 3.7 (layer-$\ell$ subspace tomography, Algorithm 3) hold.
--
--   Let $\ell+m=n$, $0<p\le\tfrac12$, $k_0\le2k$, $M\ge1$, let $\tilde U_s$ ($s\in\{0,1\}^\ell$) be $2^m\times k_0$ isometries and $\rho$ an $n$-qubit density matrix. Then:
--
--   1. Algorithm 3 uses at most $C\,2^n(n+1)M\log(1/p)$ copies.
--   2. Every output $\hat\rho_s$ is Hermitian.
--   3. For $\delta>0$, with probability at least $1-\delta$,
--   $$\sum_{s:\ \operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)\ge p}\frac{\|\hat\rho_s-\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s\|_\infty^2}{\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)}\ \le\ \frac{C\,k\,(\ell+1)\log\big(k/(p\delta)\big)}{M}.$$
--
--   The milestone version of Lemma 3.7 allows a lower bound $k\ge K$ for an unspecified constant $K$. This version covers all $k\ge1$, as needed when Algorithm 4 is run with $k=\lceil n\eta/(\Delta\varepsilon)\rceil$, which can equal $1$.
-- source:
--   Hansen–Li, STOC'27 #369, Lemma 3.7 (p. 10); same statement as the milestone subspace_tomography_error with the lower bound $K\le k$ replaced by $1\le k$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_20.hex_0b.Def_QuantumOnePCA369_PauliPCA_SubspaceTomography

namespace QuantumOnePCA369.PauliPCA

theorem subspace_tomography_error_all_k :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
        (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ),
        ℓ + m = n → 0 < p → p ≤ 1 / 2 → 1 ≤ k → k₀ ≤ 2 * k → 1 ≤ M →
        (∀ s, IsIsometry (U s)) → IsDensity ρ →
        ((alg3Protocol ch n ℓ m k₀ k M p δ U).copies : ℝ) ≤
            C * 2 ^ n * (n + 1) * M * Real.log (1 / p) ∧
          (∀ (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
              (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) (s : Bits ℓ),
            ((alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s).IsHermitian) ∧
          (0 < δ →
            1 - δ ≤ (alg3Protocol ch n ℓ m k₀ k M p δ U).prob ρ
              (fun (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
                  (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) =>
                ∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p ≤ prefixMass ℓ m ρ s),
                    opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).output rnd out s -
                        (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
                      prefixMass ℓ m ρ s ≤
                  C * k * (ℓ + 1) * Real.log (k / (p * δ)) / M)) := by sorry

end QuantumOnePCA369.PauliPCA
