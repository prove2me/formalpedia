-- Prove2me | Theorems.hex_96.hex_db.Thm_WeilConjectures_Etale_higherShriekZero_iso_pullback
-- name    : WeilConjectures.Etale.higherShriekZero_iso_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:31:47.074265+00:00
-- url     : https://prove2.me/theorems/96db0e81-ff7c-5617-a9a7-e77b4a8c11ee
-- title:
--   $R^0$ of a model of an isomorphism is the pullback
-- statement:
--   Let $j:X\to P$ be an open immersion, $p:P\to Y$ proper and $e:Y\cong X$ with $pj=e^{-1}$. Then $R^0(j,p)_!\cong e_*\cong(e^{-1})^*$ as functors (written $R^0(j,p)_!\cong\texttt{smallEtalePullback}(e)$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (a), p. 216, and Definition 6.1.2, p. 259. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.higherShriekZero_iso_pullback {X P Y : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) [IsProper p] (e : Y ≅ X) (h : j ≫ p = e.inv) :
    Nonempty (RfShriek.higher j p 0 ≅ smallEtalePullback e.hom) := by sorry
