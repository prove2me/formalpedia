-- Prove2me | Theorems.hex_91.hex_f9.Thm_FoundationsML_MultiClass_joint_feature_map_tensor_norm_bounds
-- name    : FoundationsML.MultiClass.joint_feature_map_tensor_norm_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:38.728904+00:00
-- url     : https://prove2.me/theorems/91f9980e-a2c8-5417-a6c1-5ec1ad48cad4
-- title:
--   Joint feature maps $\Psi=\Phi\otimes\Lambda$: inner-product factorization and $\|\Delta\Psi\|^2\le4R^2S^2$ (Tsochantaridis et al., Props. 19-21, 24 corrected)
-- statement:
--   These are the norm and inner-product facts for joint feature maps $\Psi=\Phi\otimes\Lambda$ used to formulate multiclass and output-feature SVMs as structural SVMs (Tsochantaridis–Joachims–Hofmann–Altun, Propositions 19, 20, 21, and a corrected Proposition 24).
--
--   Let $\Phi(x),\Phi(x')\in\mathbb R^D$ be input feature vectors and $\Lambda:\mathcal Y\to\mathbb R^K$ an output-feature map on a finite label set. The joint feature map $\Psi(x,y)=\Phi(x)\otimes\Lambda(y)$ has coordinates $\Psi(x,y)_{(d,k)}=\Phi_d(x)\Lambda_k(y)$. Put $R^2=\|\Phi(x)\|^2$ and $S^2=\max_y\|\Lambda(y)\|^2$. Then for all $y,y'\in\mathcal Y$:
--
--   1. (Proposition 21) $\langle\Psi(x,y),\Psi(x',y')\rangle=\langle\Phi(x),\Phi(x')\rangle\cdot\langle\Lambda(y),\Lambda(y')\rangle$;
--   2. $\|\Psi(x,y)-\Psi(x,y')\|^2=R^2\,\|\Lambda(y)-\Lambda(y')\|^2$;
--   3. (corrected Proposition 24) $\|\Psi(x,y)-\Psi(x,y')\|^2\le4R^2S^2$;
--   4. if $\langle\Lambda(y),\Lambda(y')\rangle\ge0$, then $\|\Psi(x,y)-\Psi(x,y')\|^2\le2R^2S^2$.
--
--   For the canonical one-hot labels $\Lambda_c(k)=e_k\in\mathbb R^K$:
--
--   5. (Proposition 19) with $w\in\mathbb R^{D\cdot K}$ and class weight vectors $v_k=(w_{(d,k)})_d$, $\langle w,\Phi(x)\otimes e_k\rangle=\langle v_k,\Phi(x)\rangle$. So the winner-take-all rule $\arg\max_k\langle v_k,\Phi(x)\rangle$ is a linear discriminant in the joint feature space;
--   6. (Proposition 20) $\|\Phi(x)\otimes e_k-\Phi(x)\otimes e_{k'}\|^2=2R^2$ for $k\neq k'$, and $0$ for $k=k'$.
--
--   The quantity $\max_{y,y'}\|\Psi(x_i,y)-\Psi(x_i,y')\|$ controls the iteration bound of the cutting-plane training algorithm. Item 3 is the valid replacement for the printed Proposition 24, which claims the bound $2R^2S^2$ for every output-feature map; item 4 recovers that bound under nonnegative label similarities.
--
--   **Formalization Note** Vectors are functions on `Fin D`, `Fin K` and `Fin D × Fin K`, and squared norms and inner products are finite sums. $S^2$ is `Finset.sup'` over the finite nonempty label type.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.1-4.2, Propositions 19, 20, 21 and 24, pp. 1470-1473 (Proposition 24 corrected: constant 4, or 2 under nonnegative label similarity)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem joint_feature_map_tensor_norm_bounds {D K : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] (φ φ' : Fin D → ℝ)
    (Λ : Y → Fin K → ℝ) :
    -- the joint feature map `Ψ = Φ ⊗ Λ`, indexed by `Fin D × Fin K`
    let Ψ : (Fin D → ℝ) → Y → Fin D × Fin K → ℝ := fun u y p => u p.1 * Λ y p.2
    let R2 : ℝ := ∑ d, φ d ^ 2
    let S2 : ℝ := univ.sup' univ_nonempty fun y => ∑ k, Λ y k ^ 2
    -- Proposition 21: the inner product factorizes
    (∀ y y', ∑ p, Ψ φ y p * Ψ φ' y' p = (∑ d, φ d * φ' d) * ∑ k, Λ y k * Λ y' k) ∧
    -- corrected Proposition 24
    (∀ y y', ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 = R2 * ∑ k, (Λ y k - Λ y' k) ^ 2) ∧
    (∀ y y', ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 ≤ 4 * R2 * S2) ∧
    (∀ y y', 0 ≤ ∑ k, Λ y k * Λ y' k → ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 ≤ 2 * R2 * S2) ∧
    -- Propositions 19 and 20: canonical label representation `Λ_c(y) = e_y`
    (∀ (w : Fin D × Fin K → ℝ) (k : Fin K),
      ∑ p, w p * (φ p.1 * (if p.2 = k then 1 else 0)) = ∑ d, w (d, k) * φ d) ∧
    (∀ k k' : Fin K, ∑ p : Fin D × Fin K,
      (φ p.1 * (if p.2 = k then 1 else 0) - φ p.1 * (if p.2 = k' then 1 else 0)) ^ 2 =
        if k = k' then 0 else 2 * R2) := by sorry

end FoundationsML.MultiClass
