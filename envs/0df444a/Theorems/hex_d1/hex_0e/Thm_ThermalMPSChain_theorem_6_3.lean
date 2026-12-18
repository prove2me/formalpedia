-- Prove2me | Theorems.hex_d1.hex_0e.Thm_ThermalMPSChain_theorem_6_3
-- name    : ThermalMPSChain.theorem_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:21.011818+00:00
-- url     : https://prove2.me/theorems/d10e2047-e86c-59a7-951e-61ef7997ed5c
-- title:
--   Theorem 6.3 — staircases (X_n⋯X₁)(X_n⋯X₁)† of quasilocal perturbations with decay ≤ 1/56 are separable
-- statement:
--   Let $\gamma\le1/56$ and let $X_1,\dots,X_n$ be operators on $n\ge1$ qubits with
--   $$X_i=I+\sum_{\ell=1}^{n-i+1}F^{(i)}_\ell,\qquad\operatorname{supp}(F^{(i)}_\ell)\subseteq[i,i+\ell-1],\quad\|F^{(i)}_\ell\|\le\gamma^\ell$$
--   (the $X_i$ are not assumed Hermitian). Then $(X_nX_{n-1}\cdots X_1)(X_nX_{n-1}\cdots X_1)^\dagger$ is a nonnegative linear combination of stabilizer product states.
--
--   Differences from the source: none.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Theorem 6.3, p. 15 (PDF p. 17)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Theorem 6.3 (Staircases of quasilocal perturbations of the identity are separable).**
arXiv:2602.13386v2, Theorem 6.3, p. 15.

Let `γ ≤ 1/56` and let `X_1, …, X_n` be operators on `n ≥ 1` qubits with
`X_i = I + ∑_{ℓ=1}^{n-i+1} F^{(i)}_ℓ`, `supp F^{(i)}_ℓ ⊆ [i, i + ℓ - 1]` and `‖F^{(i)}_ℓ‖ ≤ γ^ℓ`
(the `X_i` are not assumed Hermitian). Then `(X_n X_{n-1} ⋯ X_1)(X_n X_{n-1} ⋯ X_1)†` is a
nonnegative linear combination of stabilizer product states.

**Formalization Note.** `X_n ⋯ X_1` is `((List.range' 1 n).map X).reverse.prod`. -/
theorem theorem_6_3 (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : γ ≤ 1 / 56) (X : ℕ → Op n)
    (F : ℕ → ℕ → Op n)
    (hX : ∀ i ∈ Finset.Icc 1 n, X i = 1 + ∑ ℓ ∈ Finset.Icc 1 (n - i + 1), F i ℓ)
    (hF : ∀ i ∈ Finset.Icc 1 n, ∀ ℓ ∈ Finset.Icc 1 (n - i + 1),
      IsSupportedOn (F i ℓ) (siteSet n i (i + ℓ - 1)) ∧ opNorm (F i ℓ) ≤ γ ^ ℓ) :
    InStabCone (((List.range' 1 n).map X).reverse.prod *
      (((List.range' 1 n).map X).reverse.prod)ᴴ) := by sorry

end ThermalMPSChain
