-- Prove2me | Theorems.hex_78.hex_7e.Thm_IDPDilation_idp_product
-- name    : IDPDilation.idp_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:25.161135+00:00
-- url     : https://prove2.me/theorems/787ec8f8-8439-45ff-95fa-e5f8a49e376b
-- title:
--   The IDP is preserved under products (block-diagonal matrices)
-- statement:
--   Let $Q_1\subseteq\mathbb R^{n_1}$ and $Q_2\subseteq\mathbb R^{n_2}$ both have the integer decomposition property: for every $k\in\mathbb Z_{\ge0}$, every integer point of $kQ_i$ is a sum of $k$ integer points of $Q_i$. Then their product
--
--   $$Q_1\times Q_2=\{(x_1,x_2)\in\mathbb R^{n_1+n_2}:\ x_1\in Q_1,\ x_2\in Q_2\}$$
--
--   also has the integer decomposition property.
--
--   For a block-diagonal constraint matrix $\mathrm{diag}(D_1,D_2)$, the dilated polyhedron $M\cdot\{x\ge0:\mathrm{diag}(D_1,D_2)x=(b_1,b_2)\}$ is exactly the product of $M\cdot\{x_1\ge0:D_1x_1=b_1\}$ and $M\cdot\{x_2\ge0:D_2x_2=b_2\}$. So this is the step in the proof of Corollary 13 of Ligthart where, for $r=0$, '$A$ is block-diagonal and it suffices to show that all $D_i$ have the IDP after an $f(d)$-dilation'. Iterating it handles any number of blocks.
--
--   **Formalization Note** The IDP is the platform predicate `HasIDP`. A vector of $\mathbb R^{n_1+n_2}$ is split into its first $n_1$ and last $n_2$ coordinates via `Fin.castAdd` and `Fin.natAdd`.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Corollary 13, p. 13: 'Additionally, if r = 0, then A is block-diagonal and it suffices to show that all D_i have the IDP after an f(d)-dilation.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem idp_product {n₁ n₂ : ℕ} (Q₁ : Set (Fin n₁ → ℝ)) (Q₂ : Set (Fin n₂ → ℝ))
    (h₁ : HasIDP Q₁) (h₂ : HasIDP Q₂) :
    HasIDP {x : Fin (n₁ + n₂) → ℝ |
      (fun i => x (Fin.castAdd n₂ i)) ∈ Q₁ ∧ (fun i => x (Fin.natAdd n₁ i)) ∈ Q₂} := by
  sorry

end IDPDilation
