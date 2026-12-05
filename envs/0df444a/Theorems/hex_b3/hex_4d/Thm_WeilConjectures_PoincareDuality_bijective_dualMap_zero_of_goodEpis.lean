-- Prove2me | Theorems.hex_b3.hex_4d.Thm_WeilConjectures_PoincareDuality_bijective_dualMap_zero_of_goodEpis
-- name    : WeilConjectures.PoincareDuality.bijective_dualMap_zero_of_goodEpis
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:42.872937+00:00
-- url     : https://prove2.me/theorems/b34d5615-11ce-59cd-bd66-9a2a574b7e74
-- title:
--   Duality in degree zero by resolution
-- statement:
--   `dualMap F r s` is the pairing map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$ for $r+s=2d$, built from the trace. Let $P$ be a class of sheaves on $U$ such that each $F$ in $P$ is a quotient of some $M$ for which `dualMap` is bijective in degree $s=0$, with kernel in $P$, and $H^{2d+1}(X,j_!F)=0$ for $F$ in $P$. Then `dualMap` is bijective in degree $s=0$ for all $F$ in $P$.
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

theorem WeilConjectures.PoincareDuality.bijective_dualMap_zero_of_goodEpis
    (P : SmallEtaleAbelianSheaf (openCompl i).toScheme → Prop)
    (hres : ∀ F, P F → ∃ (M : SmallEtaleAbelianSheaf (openCompl i).toScheme) (p : M ⟶ F),
      Epi p ∧ (∀ r (h : r + 0 = 2 * d), Function.Bijective (dualMap ℓ i d Tr M r 0 h)) ∧
        P (kernel p))
    (hvan : ∀ F, P F →
      Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) (2 * d + 1))) :
    ∀ F, P F → ∀ r (h : r + 0 = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r 0 h) := by sorry
