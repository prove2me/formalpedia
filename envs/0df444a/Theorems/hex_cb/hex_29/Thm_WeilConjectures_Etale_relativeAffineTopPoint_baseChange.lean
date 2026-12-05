-- Prove2me | Theorems.hex_cb.hex_29.Thm_WeilConjectures_Etale_relativeAffineTopPoint_baseChange
-- name    : WeilConjectures.Etale.relativeAffineTopPoint_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:12:15.222399+00:00
-- url     : https://prove2.me/theorems/cb29994a-1307-5633-b553-f1840360c130
-- title:
--   The degree-zero top trace of a section commutes with base change
-- statement:
--   For models $(j,p)$ with $jp=1_S$ and their base changes along cartesian squares, the identification $R^0(j,p)_!\Lambda_\nu\cong\Lambda_\nu$ (`relativeAffineTopPoint`) commutes with the base change maps of the levels.
--   `higherShriekBaseChangeLevels` is the base change map $v^*R^n(j,p)_!\Lambda_\nu\to R^n(j',p')_!\Lambda_\nu$ on the levels $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, for cartesian squares of models.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2, p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_16.hex_4d.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineTopPoint)
open WeilConjectures.PoincareDuality (CurveTr.Lseq)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.relativeAffineTopPoint_baseChange (ℓ : ℕ) [Fact ℓ.Prime] {S P S' P' : Scheme.{0}}
    (j : S ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (h : j ≫ p = 𝟙 S)
    (j' : S' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p'] (h' : j' ≫ p' = 𝟙 S')
    {i : P' ⟶ P} {u v : S' ⟶ S} (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (ν : ℕ) :
    (smallEtalePullback v).map ((relativeAffineTopPoint ℓ j p h).hom.app ν) ≫
        (constIso v ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP 0).app ν ≫
        (relativeAffineTopPoint ℓ j' p' h').hom.app ν := by sorry
