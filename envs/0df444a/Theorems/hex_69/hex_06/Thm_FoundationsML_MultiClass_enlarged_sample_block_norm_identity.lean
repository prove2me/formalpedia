-- Prove2me | Theorems.hex_69.hex_06.Thm_FoundationsML_MultiClass_enlarged_sample_block_norm_identity
-- name    : FoundationsML.MultiClass.enlarged_sample_block_norm_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:56:41.029924+00:00
-- url     : https://prove2.me/theorems/6906dc1f-b4e0-4104-a00c-54dde4b97d96
-- title:
--   Sparsity of $\tilde S$: $\|\tilde\phi_j(y)\|_{2,p}=\|\tilde\phi_j(y)\|_{2,\infty}=\|y\|$ and $\max\sum_k\|v^k\|_{2,\infty}^2=nc\max_i\|x_i\|^2$ (eq. (19))
-- statement:
--   This is the sparsity identity behind the phase transition at $p=2$ discussed in Remark 2 of Lei, Dogan, Zhou and Kloft, including eq. (19).
--
--   Let $E$ be a real inner product space (the feature space), let $c\ge1$, and for $y\in E$ and a class $j\in\{1,\dots,c\}$ let
--   $$
--   \tilde\phi_j(y)=(0,\dots,0,\underbrace{y}_{j\text{-th}},0,\dots,0)\in E^c
--   $$
--   be the block vector with $y$ in the $j$-th component and zeros elsewhere, as in the definition (9) of the enlarged sample $\tilde S=\{\tilde\phi_j(x_i):i\le n,\ j\le c\}$. For $v=(v_1,\dots,v_c)\in E^c$ write $\|v\|_{2,p}=(\sum_j\|v_j\|^p)^{1/p}$ and $\|v\|_{2,\infty}=\max_j\|v_j\|$.
--
--   1. For every $p\ge1$, $y\in E$ and $j$,
--   $$
--   \|\tilde\phi_j(y)\|_{2,p}=\|\tilde\phi_j(y)\|_{2,\infty}=\|y\| ,
--   $$
--   so all block norms coincide on $\tilde S$.
--
--   2. (eq. (19)) Let $n\ge1$ and $x_1,\dots,x_n\in E$. Over all choices of $nc$ elements $v^1,\dots,v^{nc}\in\tilde S$ (repetitions allowed),
--   $$
--   \max_{v^1,\dots,v^{nc}\in\tilde S}\ \sum_{j=1}^c\sum_{k=1}^{nc}\|v^k_j\|^2=\max_{v^1,\dots,v^{nc}\in\tilde S}\ \sum_{k=1}^{nc}\|v^k\|_{2,\infty}^2=nc\,\max_{i\le n}\|x_i\|^2 .
--   $$
--
--   The identity gives an automatic $\ell_1$-type constraint on the column energies $(\sum_k\|v^k_j\|^2)_{j\le c}$. In the paper's explanation this is why the worst-case Rademacher complexity of $\tilde H_p$ decays like $(nc)^{-1/2}$ for $p\le2$ but only like $n^{-1/2}c^{-1/p}$ for $p>2$.
--
--   **Formalization Note** $\tilde\phi_j(y)$ is `Pi.single j y : Fin c → E`. The choices $v^1,\dots,v^{nc}$ are indexed by $\{1..n\}\times\{1..c\}$ and given by a map $V$ to the index pairs $(i,j)$ of $\tilde S$. The maximum in item 2 is stated as `IsGreatest`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.4, Remark 2 and eq. (19), pp. 12-13, with the enlarged set S~ of eq. (9), p. 10

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem enlarged_sample_block_norm_identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (x : Fin n → E) :
    (∀ (p : ℝ), 1 ≤ p → ∀ (y : E) (j : Fin c),
      (∑ j', ‖(Pi.single j y : Fin c → E) j'‖ ^ p) ^ (1 / p) = ‖y‖ ∧
      univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j' => ‖(Pi.single j y : Fin c → E) j'‖) = ‖y‖) ∧
    IsGreatest {s : ℝ | ∃ V : Fin n × Fin c → Fin n × Fin c,
        s = ∑ a, ∑ j', ‖(Pi.single (V a).2 (x (V a).1) : Fin c → E) j'‖ ^ 2}
      (n * c * (univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖x i‖)) ^ 2) := by sorry

end FoundationsML.MultiClass
