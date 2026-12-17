-- Prove2me | Theorems.hex_68.hex_13.Thm_RealQT_proposition_B_4
-- name    : RealQT.proposition_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:07.874576+00:00
-- url     : https://prove2.me/theorems/6813e249-8f90-57cd-874d-060a1bd9c0ce
-- title:
--   Proposition B.4 — closed form of $(\bar I^{(n)},\bar J^{(n)})$
-- statement:
--   Let $n\ge1$ and write $J^0=I$, $J^1=J$ and $|v|=\sum_kv_k$ for $v\in\{0,1\}^n$. The $n$-fold representation of Definition B.2 has the closed form
--
--   $$
--   \bar I^{(n)}=\sum_{v\in\{0,1\}^n,\ |v|\ \text{even}}\frac{(-1)^{|v|/2}}{2^{n-1}}\,J^{v_1}\otimes_K\cdots\otimes_K J^{v_n},\qquad
--   \bar J^{(n)}=\sum_{v\in\{0,1\}^n,\ |v|\ \text{odd}}\frac{(-1)^{(|v|-1)/2}}{2^{n-1}}\,J^{v_1}\otimes_K\cdots\otimes_K J^{v_n}.
--   $$
--
--   The closed form makes the symmetry of the recursion visible and is the basis of Corollaries B.5 and B.6.
--
--   Differences from the source:
--   - encoding: the $n$-fold matrices for $n\in\mathbb N$ → hypothesis $1\le n$; reason: Definition B.2 defines $\bar I^{(n)},\bar J^{(n)}$ only from $n=1$; Lean's placeholder at $n=0$ is excluded
--   - encoding: $(\mathbb R^2)^{\otimes n}$ with Kronecker products → matrices indexed by $\{0,1\}^n$, Kronecker products entrywise; reason: same matrices in the standard product basis
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 44 (PDF p. 44), Proposition B.4, eqs. (67a)–(67b)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition B.4** (closed form of the n-fold representation, eqs. (67a)–(67b), p. 44).
For `n ≥ 1`, with `J⁰ = I`, `J¹ = J` and `w(v) = ∑ₖ vₖ`:
`Ī⁽ⁿ⁾ = ∑_{v ∈ {0,1}ⁿ, w(v) even} 2^{-(n-1)} (-1)^{w(v)/2} J^{v₁} ⊗ ⋯ ⊗ J^{vₙ}` and
`J̄⁽ⁿ⁾ = ∑_{v ∈ {0,1}ⁿ, w(v) odd} 2^{-(n-1)} (-1)^{(w(v)-1)/2} J^{v₁} ⊗ ⋯ ⊗ J^{vₙ}`. -/
theorem proposition_B_4 (n : ℕ) (hn : 1 ≤ n) :
    Ibar n = ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 => Even (∑ k, (v k : ℕ))),
        ((1 / 2 ^ (n - 1) : ℝ) * (-1) ^ ((∑ k, (v k : ℕ)) / 2)) •
          Matrix.of (fun x y : Fin n → Fin 2 => ∏ k, (J2 ^ (v k : ℕ)) (x k) (y k)) ∧
    Jbar n = ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 => Odd (∑ k, (v k : ℕ))),
        ((1 / 2 ^ (n - 1) : ℝ) * (-1) ^ ((∑ k, (v k : ℕ) - 1) / 2)) •
          Matrix.of (fun x y : Fin n → Fin 2 => ∏ k, (J2 ^ (v k : ℕ)) (x k) (y k)) := by sorry

end RealQT
