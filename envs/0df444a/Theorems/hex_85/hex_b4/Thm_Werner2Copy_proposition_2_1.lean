-- Prove2me | Theorems.hex_85.hex_b4.Thm_Werner2Copy_proposition_2_1
-- name    : Werner2Copy.proposition_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:01.722357+00:00
-- url     : https://prove2.me/theorems/85b4a77b-7222-5e1a-8774-2f724848bccc
-- title:
--   Proposition 2.1 — a symmetric vector of $H\vee H$ has a symmetric Schmidt decomposition $\sum_is_i\,v_i\otimes v_i$
-- statement:
--   Let $H\cong\mathbb C^n$ ($n=\dim H$, identified through an orthonormal basis). For every symmetric vector $\psi\in H\vee H$, i.e. $\psi(i,j)=\psi(j,i)$ for all $i,j$, there are numbers $s_1\ge s_2\ge\dots\ge s_n\ge0$ and an orthonormal basis $v_1,\dots,v_n$ of $H$ such that
--
--   $$
--   \psi=\sum_{i=1}^ns_i\,v_i\otimes v_i .\tag{1}
--   $$
--
--   Differences from the source:
--   - encoding: a finite-dimensional Hilbert space $H$ and $\psi\in H\vee H$ ($F_H\psi=\psi$) → $H=\mathbb C^n$ (`EuclideanSpace ℂ (Fin n)`) and $\psi:\mathrm{Fin}\,n\times\mathrm{Fin}\,n\to\mathbb C$ with $\psi(i,j)=\psi(j,i)$; reason: the paper's proof identifies $H\cong\mathbb C^n$; the flip is basis independent (p. 4), so in coordinates $F_H\psi=\psi$ is $\psi(i,j)=\psi(j,i)$
--   - encoding: $s_1\ge\dots\ge s_n\ge0$, indices $1,\dots,n$ → $s:\mathrm{Fin}\,n\to\mathbb R$, nonnegative and `Antitone`; reason: 0-based re-indexing of the same ordered family
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Proposition 2.1, p. 4

import Mathlib
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Proposition 2.1**, arXiv:2607.21367v3, p. 4. Identify `H ≅ C^n` (as in the paper's proof).
For every symmetric vector `ψ ∈ H ∨ H` (i.e. `F_H ψ = ψ`, which in coordinates is
`ψ(i, j) = ψ(j, i)`) there are numbers `s_1 ≥ s_2 ≥ ⋯ ≥ s_n ≥ 0` and an orthonormal basis
`v_1, …, v_n` of `H` with `ψ = Σ_k s_k v_k ⊗ v_k` (Eq. (1)). -/
theorem proposition_2_1 (n : ℕ) (ψ : Fin n × Fin n → ℂ) (hψ : ∀ i j, ψ (i, j) = ψ (j, i)) :
    ∃ s : Fin n → ℝ, (∀ k, 0 ≤ s k) ∧ Antitone s ∧
      ∃ v : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ψ = ∑ k, (s k : ℂ) • tensor (fun i => v k i) (fun i => v k i) := by sorry

end Werner2Copy
