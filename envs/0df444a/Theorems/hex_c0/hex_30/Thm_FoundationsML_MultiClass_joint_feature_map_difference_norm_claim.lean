-- Prove2me | Theorems.hex_c0.hex_30.Thm_FoundationsML_MultiClass_joint_feature_map_difference_norm_claim
-- name    : FoundationsML.MultiClass.joint_feature_map_difference_norm_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:43.59142+00:00
-- url     : https://prove2.me/theorems/c03019c7-df94-5a22-8795-8bd5f4d5db8b
-- title:
--   Claimed bound $\|\Psi(x_i,y)-\Psi(x_i,y')\|^2\le2R_i^2S^2$ for $\Psi=\Phi\otimes\Lambda$ (Tsochantaridis et al., Prop. 24, as printed; false)
-- statement:
--   This is Proposition 24 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005), a norm bound for joint feature maps built from output features. The claim, as printed, is **false**; this entry records it so that it can be refuted. The corrected statement is proved separately.
--
--   Let $\Phi(x_i)\in\mathbb R^D$ be the input features of an example and $\Lambda:\mathcal Y\to\mathbb R^K$ an output-feature map on a finite label set. Form the joint feature map $\Psi(x,y)=\Phi(x)\otimes\Lambda(y)\in\mathbb R^{D\cdot K}$, with coordinates $\Psi(x,y)_{(d,k)}=\Phi_d(x)\Lambda_k(y)$. Put $R_i=\|\Phi(x_i)\|$ and $S=\max_{y\in\mathcal Y}\|\Lambda(y)\|$. The claim is that for all $y,y'\in\mathcal Y$
--
--   $$
--   \|\Psi(x_i,y)-\Psi(x_i,y')\|^2\ \le\ 2R_i^2S^2 .
--   $$
--
--   The claim generalizes Proposition 20 of the source, where $\Lambda$ is the canonical one-hot representation, and enters the iteration bound of the cutting-plane algorithm through $R_i$.
--
--   **Formalization Note** The feature vector $\Phi(x_i)$ is an arbitrary `φ : Fin D → ℝ`, the joint feature map is indexed by `Fin D × Fin K`, squared norms are sums of squares, and $S^2$ is the maximum over labels of $\|\Lambda(y)\|^2$.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.2.3, Proposition 24, p. 1473 (generalizing Proposition 20, p. 1471)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem joint_feature_map_difference_norm_claim (D K : ℕ) {Y : Type} [Fintype Y] [Nonempty Y]
    (φ : Fin D → ℝ) (Λ : Y → Fin K → ℝ) (y y' : Y) :
    ∑ p : Fin D × Fin K, (φ p.1 * Λ y p.2 - φ p.1 * Λ y' p.2) ^ 2 ≤
      2 * (∑ d, φ d ^ 2) * univ.sup' univ_nonempty (fun z => ∑ k, Λ z k ^ 2) := by sorry

end FoundationsML.MultiClass
