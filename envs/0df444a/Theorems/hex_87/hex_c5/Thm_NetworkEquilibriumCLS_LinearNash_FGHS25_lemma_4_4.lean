-- Prove2me | Theorems.hex_87.hex_c5.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_4
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:05.464772+00:00
-- url     : https://prove2.me/theorems/87c51a76-ae2b-4ef3-9f01-9fc02544d1ee
-- title:
--   Gradients of the mesa construction (FGHS25 Lemma 4.4)
-- statement:
--   **Lemma 4.4** (FGHS25). Let $\ell=1/N$ for some $N\in\mathbb N$, $N\ge1$, let $\Gamma\ge6/\ell$, and for every $p\in G=\{0,\ell,\dots,1\}^2$ let $A^p=(a^p_c,a^p_r,a^p_t,a^p_l,a^p_b)\in[0.4,0.6]^5$ and $g^p\in[-0.01,0.01]^2$. Assume that for all adjacent $p,p'\in G$ (i.e. $\|p-p'\|_\infty\le\ell$):
--
--   1. $\|g^p-g^{p'}\|_\infty\le\ell$;
--   2. for all $i,j\in\{c,r,t,l,b\}$, $\ \big|a^{p'}_i-a^p_j-\langle 2g^p,\,p'-p\rangle\big|\le\ell^2$.
--
--   Define $f:[0,1]^2\to\mathbb R$ by $f(x):=\max_{p\in G}M(x;p,A^p,g^p)$. Then for every $p\in G$ and every $x\in[0,1]^2$ with $\|x-p\|_\infty\le\ell/2$ at which $f$ is differentiable:
--
--   - if $g^p_1\ge10\ell$ then $\dfrac{\partial f}{\partial x_1}(x)\ge g^p_1-\ell$;
--   - if $g^p_1\le-10\ell$ then $\dfrac{\partial f}{\partial x_1}(x)\le g^p_1+\ell$;
--   - if $g^p_2\ge10\ell$ then $\dfrac{\partial f}{\partial x_2}(x)\ge g^p_2-\ell$;
--   - if $g^p_2\le-10\ell$ then $\dfrac{\partial f}{\partial x_2}(x)\le g^p_2+\ell$.
--
--   This is the key property of the mesa construction: wherever the prescribed half-gradient is large, every gradient of the constructed function has the same sign. It yields Claim 4 in the proof of Proposition 4.1.
--
--   **Formalization Note** $f$ is `mesaMax N Γ A g`, defined on all of $\mathbb R^2$. Differentiability is Fréchet differentiability on $\mathbb R^2$, and $\partial f/\partial x_k$ is `fderiv ℝ f x (Pi.single k 1)` with 0-based $k$. Grid points are indexed by $(i,j)\in\{0,\dots,N\}^2$, and $\langle 2g^p,p'-p\rangle$ is written as a sum over coordinates.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.2, Lemma 4.4 (pp. 26-28)

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem lemma_4_4 (N : ℕ) (hN : 0 < N) (Γ : ℝ) (hΓ : 6 / (1 / (N : ℝ)) ≤ Γ)
    (A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ)
    (hA : ∀ q i, 0.4 ≤ A q i ∧ A q i ≤ 0.6) (hg : ∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01)
    (h1 : ∀ q q', dInf (gridPt N q) (gridPt N q') ≤ 1 / (N : ℝ) → dInf (g q) (g q') ≤ 1 / (N : ℝ))
    (h2 : ∀ q q', dInf (gridPt N q) (gridPt N q') ≤ 1 / (N : ℝ) → ∀ i j,
      |A q' i - A q j - ∑ k, 2 * g q k * (gridPt N q' k - gridPt N q k)| ≤ (1 / (N : ℝ)) ^ 2)
    (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) (hd : DifferentiableAt ℝ (mesaMax N Γ A g) x) :
    (10 * (1 / (N : ℝ)) ≤ g q 0 → g q 0 - 1 / (N : ℝ) ≤ fderiv ℝ (mesaMax N Γ A g) x (Pi.single 0 1)) ∧
    (g q 0 ≤ -(10 * (1 / (N : ℝ))) → fderiv ℝ (mesaMax N Γ A g) x (Pi.single 0 1) ≤ g q 0 + 1 / (N : ℝ)) ∧
    (10 * (1 / (N : ℝ)) ≤ g q 1 → g q 1 - 1 / (N : ℝ) ≤ fderiv ℝ (mesaMax N Γ A g) x (Pi.single 1 1)) ∧
    (g q 1 ≤ -(10 * (1 / (N : ℝ))) → fderiv ℝ (mesaMax N Γ A g) x (Pi.single 1 1) ≤ g q 1 + 1 / (N : ℝ)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
