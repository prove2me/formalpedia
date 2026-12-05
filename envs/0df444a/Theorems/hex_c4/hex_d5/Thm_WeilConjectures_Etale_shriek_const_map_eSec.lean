-- Prove2me | Theorems.hex_c4.hex_d5.Thm_WeilConjectures_Etale_shriek_const_map_eSec
-- name    : WeilConjectures.Etale.shriek_const_map_eSec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:05.996887+00:00
-- url     : https://prove2.me/theorems/c4d5e9ab-317d-5031-84db-d2592d4ffece
-- title:
--   A coefficient map multiplies the canonical section
-- statement:
--   For étale $R$ over $X$ and $\varphi:\mathbb Z/N\to\mathbb Z/N'$ with $\varphi(1)=k\cdot1$, $R_!(\varphi)$ sends the canonical section of $R_!(\mathbb Z/N)$ to $k$ times that of $R_!(\mathbb Z/N')$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8, p. 266. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
universe u
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.shriek_const_map_eSec (R : X.Etale) {N N' : ℕ} (φ : zmodAb.{u} N ⟶ zmodAb.{u} N') (k : ℤ)
    (hk : φ (ULift.up 1) = k • ULift.up 1) :
    ((shriek R.hom).map ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ)).hom.app (op R)
        (eSec R N) = k • eSec R N' := by sorry
