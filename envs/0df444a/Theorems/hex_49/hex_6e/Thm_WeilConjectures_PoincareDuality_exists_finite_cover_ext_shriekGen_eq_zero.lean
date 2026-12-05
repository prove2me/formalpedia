-- Prove2me | Theorems.hex_49.hex_6e.Thm_WeilConjectures_PoincareDuality_exists_finite_cover_ext_shriekGen_eq_zero
-- name    : WeilConjectures.PoincareDuality.exists_finite_cover_ext_shriekGen_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:55:00.637862+00:00
-- url     : https://prove2.me/theorems/496e7f35-12e3-568a-83b2-47783b0b734c
-- title:
--   Ext classes from a generator sheaf die on a finite cover
-- statement:
--   Here, for étale $j:V\to U$, `shriekGen ℓ j ν` $=j_!\Lambda_\nu$ is the generator sheaf with $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and `shriekGenMap` the map $j'_!\Lambda_\nu\to j_!\Lambda_\nu$ induced by $h:V'\to V$. For $V$ quasi-compact, $U$ locally noetherian, $s>0$ and $y\in\mathrm{Ext}^s(j_!\Lambda_\nu,\mathbb Q_\ell/\mathbb Z_\ell)$, there is a finite étale covering family $(W_k\to V)$ with constructible generator sheaves on which $y$ dies.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.exists_finite_cover_ext_shriekGen_eq_zero {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [CompactSpace V] [IsLocallyNoetherian U]
    (ν : ℕ) (hG : IsConstructibleTorsion (shriekGen ℓ j ν)) (s : ℕ) (hs : 0 < s)
    (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s) :
    ∃ (n : ℕ) (Wk : Fin n → Scheme.{0}) (hk : ∀ k, Wk k ⟶ V) (_ : ∀ k, Etale (hk k)),
      ⋃ k, Set.range (hk k) = Set.univ ∧
      (∀ k, IsConstructibleTorsion (shriekGen ℓ (hk k ≫ j) ν)) ∧
      ∀ k, (Ext.mk₀ (shriekGenMap ℓ j (hk k) ν)).comp y (zero_add s) = 0 := by sorry
