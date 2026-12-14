-- Prove2me | Theorems.hex_71.hex_d8.Thm_CatalyticQEC_theorem_1_1
-- name    : CatalyticQEC.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:49.433694+00:00
-- url     : https://prove2.me/theorems/71d82554-7c23-50bb-9c74-d58c55cdb287
-- title:
--   Theorem 1.1 — every subspace V ≤ (Z₂)^{2n} is symp(V) ⊕ iso(V) in a symplectic basis
-- statement:
--   Let $V$ be a subspace of $(\mathbb Z_2)^{2n}$ of dimension $m$. Then there are a symplectic basis of $(\mathbb Z_2)^{2n}$ of hyperbolic pairs $(u_i,v_i)$, $i=0,\dots,n-1$, and $c,\ell\ge0$ with $2c+\ell=m$ (and $c+\ell\le n$) such that $\{u_0,\dots,u_{c+\ell-1},v_0,\dots,v_{c-1}\}$ is a basis of $V$; equivalently $V=\mathrm{symp}(V)\oplus\mathrm{iso}(V)$ where $\mathrm{symp}(V)=\mathrm{span}\{u_0,\dots,u_{c-1},v_0,\dots,v_{c-1}\}$ is symplectic and $\mathrm{iso}(V)=\mathrm{span}\{u_c,\dots,u_{c+\ell-1}\}$ is isotropic.
--
--   Differences from the source:
--   - encoding: indices i = 1, …, n; u_1..u_{c+ℓ}, v_1..v_c → indices 0, …, n − 1; u_0..u_{c+ℓ−1}, v_0..v_{c−1}; c + ℓ ≤ n stated; reason: 0-based Fin n; the paper's indices presuppose c + ℓ ≤ n
-- source:
--   arXiv:quant-ph/0608027v2, Theorem 1.1, p. 6

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Theorem 1.1 (p. 6).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Theorem 1.1** (p. 6). Every subspace `V ≤ (Z₂)^{2n}` of dimension `m` has a symplectic basis
`(u_i, v_i)` of `(Z₂)^{2n}` (0-based: `i = 0, …, n-1`) and `c, ℓ ≥ 0` with `2c + ℓ = m` such that
`{u_0, …, u_{c+ℓ-1}, v_0, …, v_{c-1}}` is a basis of `V`; equivalently `V = symp(V) ⊕ iso(V)` with
`symp(V) = span{u_0..u_{c-1}, v_0..v_{c-1}}` symplectic and `iso(V) = span{u_c..u_{c+ℓ-1}}` isotropic. -/
theorem theorem_1_1 (n : ℕ) (V : Submodule (ZMod 2) (SympVec (Fin n))) :
    ∃ (u v : Fin n → SympVec (Fin n)) (c ℓ : ℕ),
      IsSymplecticBasis u v ∧ 2 * c + ℓ = Module.finrank (ZMod 2) V ∧ c + ℓ ≤ n ∧
      LinearIndependent (ZMod 2)
        (Sum.elim (fun i : {i : Fin n // (i : ℕ) < c + ℓ} => u i)
          (fun i : {i : Fin n // (i : ℕ) < c} => v i)) ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c + ℓ} ∪ v '' {i | (i : ℕ) < c}) = V ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c}) ⊓
          Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = ⊥ ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c}) ⊔
          Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = V ∧
      IsSymplecticSubspace
        (Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c})) ∧
      IsIsotropic (Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ})) := by sorry

end CatalyticQEC
