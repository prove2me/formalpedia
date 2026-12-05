-- Prove2me | Theorems.hex_b7.hex_f6.Thm_WeilConjectures_Etale_relativeAffineTopPoint_unit
-- name    : WeilConjectures.Etale.relativeAffineTopPoint_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:12:15.560211+00:00
-- url     : https://prove2.me/theorems/b7f63e54-6ad7-5ee2-a056-1636f6525244
-- title:
--   The point trace of an open and closed section is inverse to the unit
-- statement:
--   Let $e:S\cong X$, $j:X\to P$ an open and closed immersion and $p:P\to S$ proper with $p\circ j\circ e=1_S$. At each level $\nu$, the inverse of the source transport along $e$ (`higherShriekConstSourceIso`), followed by the point trace `relativeAffineTopPoint (e ≫ j) p h`, the unit $\Lambda_S\to(pj)_*(pj)^*\Lambda_S$ and `constIso`, equals the reading $R^0(j,p)_!\Lambda_X\cong p_*j_*\Lambda_X\cong(pj)_*\Lambda_X$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 a), p. 358; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_16.hex_4d.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.relativeAffineTopPoint_unit (ℓ : ℕ) [Fact ℓ.Prime] {S X P : Scheme.{0}} (e : S ≅ X) (j : X ⟶ P)
    [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ S) [IsProper p] (h : (e.hom ≫ j) ≫ p = 𝟙 S) (ν : ℕ) :
    (higherShriekConstSourceIso ℓ e j p 0).inv.app ν ≫ (relativeAffineTopPoint ℓ (e.hom ≫ j) p h).hom.app ν ≫
      (smallEtalePullbackPushforwardAdjunction (j ≫ p)).unit.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      (smallEtalePushforward (j ≫ p)).map (constIso (j ≫ p) ((CurveTr.Lseq ℓ).obj ν)).hom =
    (higherDirectImageZeroIso p).hom.app ((shriek j).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforwardComp j p).hom.app ((CurveTr.Dsh ℓ X).obj ν) := by sorry
