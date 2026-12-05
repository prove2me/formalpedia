-- Prove2me | Theorems.hex_89.hex_91.Thm_WeilConjectures_PoincareDuality_dualAt_of_iso
-- name    : WeilConjectures.PoincareDuality.dualAt_of_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:50.415859+00:00
-- url     : https://prove2.me/theorems/8991d1f6-9705-55c3-aaad-37bd580e0f4d
-- title:
--   Duality is invariant under isomorphism
-- statement:
--   `dualMap F r s` is the pairing map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$ for $r+s=2d$, built from the trace. If $F\cong G$ and `dualMap` is bijective for $G$ in degrees $(r,s)$, it is for $F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.dualAt_of_iso {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (e : F ≅ G) (s : ℕ)
    (hG : ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr G r s h)) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := by sorry
