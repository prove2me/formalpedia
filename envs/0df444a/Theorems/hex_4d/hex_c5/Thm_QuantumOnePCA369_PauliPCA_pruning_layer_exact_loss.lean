-- Prove2me | Theorems.hex_4d.hex_c5.Thm_QuantumOnePCA369_PauliPCA_pruning_layer_exact_loss
-- name    : QuantumOnePCA369.PauliPCA.pruning_layer_exact_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:00.860697+00:00
-- url     : https://prove2.me/theorems/4dc55a80-b870-52e1-bc99-7a3bd6dacab7
-- title:
--   Exact pruning loses at most $(1-\lambda)/(\lambda k)$ per layer
-- statement:
--   Let $\rho$ be an $n$-qubit density matrix with a unit eigenvector $|\psi\rangle$, $\rho|\psi\rangle=\lambda|\psi\rangle$, $\lambda>0$. Split the qubits into a prefix of length $\ell$ and a suffix of length $m=n-\ell$. For each prefix $s\in\{0,1\}^\ell$ let $|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle$, and let $\tilde U_s\in\mathbb C^{2^m\times w}$ have orthonormal columns. Let $k\ge1$, and let $V_sV_s^\dagger$ be the orthogonal projection onto a top-$k$ eigenspace of the exact compressed block
--
--   $$\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s .$$
--
--   Then the total mass of the top eigenvector discarded at this layer satisfies
--
--   $$\sum_{s\in\{0,1\}^\ell}\big\|(I-V_sV_s^\dagger)\,\tilde U_s^\dagger|\psi_s\rangle\big\|_2^2\;\le\;\frac{1-\lambda}{\lambda k}.$$
--
--   This is the noise-free ($\xi_s=0$) form of the per-layer estimate (7) in the proof of Lemma 4.3, summed over a whole layer, with constant $1$. Each pruning layer of Algorithm 4 with exact block estimates loses at most $(1-\lambda)/(\lambda k)$ of the top eigenvector. With $k=\lceil n\eta/(\Delta\varepsilon)\rceil$ and $1-\lambda\le\eta$, this is at most $\varepsilon\Delta/(n\lambda)$ per layer.
--
--   **Formalization Note** The block $(\langle s|\otimes I)\rho(|s\rangle\otimes I)$ is `prefixBlock ℓ m ρ s` and $|\psi_s\rangle$ is `fun y => ψ (joinBits n s y)`. `IsTopKProj` is the top-$k$ eigenprojection predicate (ties broken arbitrarily) and `IsIsometry` means $U^\dagger U=I$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): the estimate $\|(I-V_sV_s^\dagger)\tilde U_s^\dagger|\psi_s\rangle\|_2^2\lesssim\frac1k\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\frac{\operatorname{tr}(|s\rangle\langle s|\otimes I\nu)}{\lambda k}+\frac{k\|\xi_s\|_\infty^2}{\lambda\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)}$ obtained from Lemma 4.2, together with $\operatorname{tr}((\langle s|\otimes\tilde U_s^\dagger)\nu(|s\rangle\otimes\tilde U_s))\le\operatorname{tr}(|s\rangle\langle s|\otimes I\nu)$, in the noise-free case $\xi_s=0$, summed over $s\in\{0,1\}^\ell$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem pruning_layer_exact_loss :
    ∀ {n ℓ m w k : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam : ℝ)
      (Ut : Bits ℓ → Matrix (Bits m) (Fin w) ℂ) (Pj : Bits ℓ → Matrix (Fin w) (Fin w) ℂ),
      ℓ + m = n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < lam → 1 ≤ k →
      (∀ s, IsIsometry (Ut s)) →
      (∀ s, IsTopKProj ((Ut s).conjTranspose * prefixBlock ℓ m ρ s * Ut s) (Pj s) k) →
      ∑ s, normSq2 ((1 - Pj s).mulVec
          ((Ut s).conjTranspose.mulVec (fun y : Bits m => ψ (joinBits n s y)))) ≤
        (1 - lam) / (lam * k) := by sorry

end QuantumOnePCA369.PauliPCA
