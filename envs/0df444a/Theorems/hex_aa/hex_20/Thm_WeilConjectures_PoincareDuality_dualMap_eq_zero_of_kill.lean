-- Prove2me | Theorems.hex_aa.hex_20.Thm_WeilConjectures_PoincareDuality_dualMap_eq_zero_of_kill
-- name    : WeilConjectures.PoincareDuality.dualMap_eq_zero_of_kill
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:42.365157+00:00
-- url     : https://prove2.me/theorems/aa201c3e-b905-52f4-a576-f5d17fc4fa0e
-- title:
--   A class killed by an epimorphism is zero
-- statement:
--   `dualMap F r s` is the pairing map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$ for $r+s=2d$, built from the trace. Let $p:M\to F$ be an epimorphism and $y\in\mathrm{Ext}^{s+1}(F,\mathbb Q_\ell/\mathbb Z_\ell)$ with `dualMap` $(y)=0$ and $p^*y=0$. If `dualMap` is surjective for $M$ and injective for $\ker p$ in degree $s$, then $y=0$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.15, p. 145 (PDF p. 161): a natural transformation of δ-functors which is an isomorphism on a class of objects with enough epimorphisms is an isomorphism. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

theorem WeilConjectures.PoincareDuality.dualMap_eq_zero_of_kill {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F)
    (hp : Epi p) (r s : ℕ) (h : r + (s + 1) = 2 * d) (h₁ : (r + 1) + s = 2 * d)
    (y : Ext F (qSh ℓ (openCompl i).toScheme) (s + 1)) (hy : dualMap ℓ i d Tr F r (s + 1) h y = 0)
    (hpy : (Ext.mk₀ p).comp y (zero_add (s + 1)) = 0)
    (hM : Function.Surjective (dualMap ℓ i d Tr M (r + 1) s h₁))
    (hK : Function.Injective (dualMap ℓ i d Tr (kernel p) (r + 1) s h₁)) : y = 0 := by sorry
