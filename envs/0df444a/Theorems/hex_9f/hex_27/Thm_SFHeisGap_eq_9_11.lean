-- Prove2me | Theorems.hex_9f.hex_27.Thm_SFHeisGap_eq_9_11
-- name    : SFHeisGap.eq_9_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:41.81583+00:00
-- url     : https://prove2.me/theorems/9f2799f6-8878-573b-b99c-49bfec2dbc38
-- title:
--   Eqs. (9)-(11) — $\lambda_*>0$ is well defined, $K^m|0^n\rangle\in LY(r)$, and $\psi=\Pi_*|0^n\rangle=\lim K^m|0^n\rangle/\lambda_*^m$ is a nonzero $\lambda_*$-eigenvector in $LY(r)$
-- statement:
--   Let $r>1$ and let $K\in LY(r)$ be a positive semidefinite $n$-qubit operator. Then $\langle0^n|K|0^n\rangle>0$ (the value of the generating polynomial of $K$ at $0$); $\lambda_*=\max\{\lambda:\ \text{some eigenvector }v\text{ of }K\text{ with eigenvalue }\lambda\text{ has }\langle v|0^n\rangle\neq0\}$ exists and $\lambda_*>0$; $K^m\in LY(r)$ and $K^m|0^n\rangle\in LY(r)$ for every $m\ge1$; and the vector $\psi=\Pi_*|0^n\rangle$ — characterized by $K\psi=\lambda_*\psi$ and $\langle v|0^n\rangle=\langle v|\psi\rangle$ for every $\lambda_*$-eigenvector $v$, i.e. $\Pi_*$ is the orthogonal projector onto the $\lambda_*$-eigenspace — satisfies $\psi=\lim_{m\to\infty}K^m|0^n\rangle/\lambda_*^m$ (9), $\psi\neq0$, $K\psi=\lambda_*\psi$ (10) and $\psi\in LY(r)$ (11).
--
--   Differences from the source:
--   - reading: λ* = max{λ_j : ⟨0^n|ψ_j⟩ ≠ 0} for an arbitrary orthonormal eigenbasis {ψ_j} of K → λ* the greatest λ such that some eigenvector v with eigenvalue λ has ⟨v|0^n⟩ ≠ 0 (IsGreatest of that set); reason: for any orthonormal eigenbasis, some basis vector of eigenvalue λ overlaps |0^n⟩ iff Π_λ|0^n⟩ ≠ 0 iff some λ-eigenvector overlaps |0^n⟩; the basis-free form is the same number and states well-definedness explicitly
--   - encoding: ψ = Π*|0^n⟩ with Π* the projector onto the λ*-eigenspace → ∃ ψ with Kψ = λ*ψ and ⟨v|0^n⟩ − ⟨v|ψ⟩ = 0 for every λ*-eigenvector v, together with the limit, ψ ≠ 0 and ψ ∈ LY(r); reason: these two conditions characterize the orthogonal projection of |0^n⟩ onto the eigenspace uniquely
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Eqs. (9)-(11) (proof of Theorem 2), p. 6

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Eqs. (9)-(11)** (arXiv:2607.14401v1, proof of Theorem 2, p. 6). Let `r > 1` and let `K` be a
positive semidefinite `n`-qubit operator in `LY(r)`. Then:
* `⟨0^n|K|0^n⟩ > 0` (it is the value at `0` of the generating polynomial of `K`);
* `λ* = max {λ : some eigenvector v of K with eigenvalue λ has ⟨v|0^n⟩ ≠ 0}` is well defined
  (the set has a greatest element) and positive;
* `K^m ∈ LY(r)` and `K^m|0^n⟩ ∈ LY(r)` for every `m ≥ 1`;
* the vector `ψ = Π*|0^n⟩` (`Π*` the orthogonal projector onto the `λ*`-eigenspace, characterized
  by `Kψ = λ*ψ` and `|0^n⟩ − ψ ⊥` that eigenspace) is the limit `lim_{m→∞} K^m|0^n⟩/λ*^m` (9),
  `ψ ≠ 0` and `Kψ = λ*ψ` (10), and `ψ ∈ LY(r)` (11). -/
theorem eq_9_11 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) :
    (0 : ℂ) < K 0 0 ∧
    ∃ lstar : ℝ,
      IsGreatest {lam : ℝ | ∃ v : Tensor n, K *ᵥ v = (lam : ℂ) • v ∧ star v ⬝ᵥ ket0 n ≠ 0} lstar ∧
      0 < lstar ∧
      (∀ m : ℕ, 1 ≤ m → IsLY r (flatten (K ^ m)) ∧ IsLY r ((K ^ m) *ᵥ ket0 n)) ∧
      ∃ ψ : Tensor n,
        (K *ᵥ ψ = (lstar : ℂ) • ψ ∧
          ∀ v : Tensor n, K *ᵥ v = (lstar : ℂ) • v → star v ⬝ᵥ (ket0 n - ψ) = 0) ∧
        Filter.Tendsto (fun m : ℕ => ((lstar : ℂ) ^ m)⁻¹ • ((K ^ m) *ᵥ ket0 n))
          Filter.atTop (nhds ψ) ∧
        ψ ≠ 0 ∧ IsLY r ψ := by sorry

end SFHeisGap
