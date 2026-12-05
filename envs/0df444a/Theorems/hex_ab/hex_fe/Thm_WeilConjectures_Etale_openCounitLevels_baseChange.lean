-- Prove2me | Theorems.hex_ab.hex_fe.Thm_WeilConjectures_Etale_openCounitLevels_baseChange
-- name    : WeilConjectures.Etale.openCounitLevels_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:11:55.103255+00:00
-- url     : https://prove2.me/theorems/abfeff0e-8b23-5199-badd-0e6d99434d43
-- title:
--   The open counit commutes with base change
-- statement:
--   Let $\iota:W\to X$, $\iota':W'\to X'$ be open immersions with a cartesian square $(v_W,\iota',\iota,v_X)$. At each level $\nu$, $v_X^*$ of the open counit $\kappa_\iota:R^0(\iota,1)_!\Lambda_W\to\Lambda_X$ followed by $v_X^*\Lambda\cong\Lambda$ equals the base change map $\beta_{(\iota,1)}$ followed by $\kappa_{\iota'}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.1, p. 213; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.1, p. 220. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.openCounitLevels_baseChange (ℓ : ℕ) [Fact ℓ.Prime] {W X W' X' : Scheme.{0}}
    (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X') [IsOpenImmersion ι'] {vW : W' ⟶ W} {vX : X' ⟶ X}
    (hJ : IsPullback vW ι' ι vX) (hP : IsPullback vX (𝟙 X') (𝟙 X) vX) (ν : ℕ) :
    (smallEtalePullback vX).map ((openCounitLevels ℓ ι).app ν) ≫ (constIso vX ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ ι (𝟙 X) ι' (𝟙 X') hJ hP 0).app ν ≫ (openCounitLevels ℓ ι').app ν := by sorry
