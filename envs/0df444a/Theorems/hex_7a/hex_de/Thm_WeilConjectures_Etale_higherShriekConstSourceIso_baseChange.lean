-- Prove2me | Theorems.hex_7a.hex_de.Thm_WeilConjectures_Etale_higherShriekConstSourceIso_baseChange
-- name    : WeilConjectures.Etale.higherShriekConstSourceIso_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:31:58.894339+00:00
-- url     : https://prove2.me/theorems/7ade36f2-9857-5646-8fac-3dba3d350d4d
-- title:
--   Transport of the source along an isomorphism commutes with base change
-- statement:
--   For isomorphisms $e:X\cong Y$, $e':X'\cong Y'$ compatible with cartesian squares and models $(j,p)$ on $Y$, the identification $R^n(je,p)_!\Lambda\cong R^n(j,p)_!\Lambda$ (`higherShriekConstSourceIso`) commutes with the base change maps of the levels.
--   `higherShriekBaseChangeLevels` is the base change map $v^*R^n(j,p)_!\Lambda_\nu\to R^n(j',p')_!\Lambda_\nu$ on the levels $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, for cartesian squares of models.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2, p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (higherShriekConstSourceIso)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.higherShriekConstSourceIso_baseChange (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P S X' Y' P' S' : Scheme.{0}} (e : X ≅ Y) (e' : X' ≅ Y') (j : Y ⟶ P) (j' : Y' ⟶ P')
    [IsOpenImmersion j] [IsOpenImmersion j'] (p : P ⟶ S) (p' : P' ⟶ S')
    {uX : X' ⟶ X} {u : Y' ⟶ Y} {i : P' ⟶ P} {v : S' ⟶ S}
    (hE : IsPullback uX e'.hom e.hom u) (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (n ν : ℕ) :
    (smallEtalePullback v).map ((higherShriekConstSourceIso ℓ e j p n).hom.app ν) ≫
        (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP n).app ν =
      (higherShriekBaseChangeLevels ℓ (e.hom ≫ j) p (e'.hom ≫ j') p' (hE.paste_vert hJ) hP n).app ν ≫
        (higherShriekConstSourceIso ℓ e' j' p' n).hom.app ν := by sorry
