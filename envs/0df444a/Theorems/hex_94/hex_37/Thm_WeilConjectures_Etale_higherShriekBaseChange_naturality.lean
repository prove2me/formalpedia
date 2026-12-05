-- Prove2me | Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
-- name    : WeilConjectures.Etale.higherShriekBaseChange_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:17.452514+00:00
-- url     : https://prove2.me/theorems/9437ec58-45cd-5f09-80fe-28556a26a52d
-- title:
--   The base change map for compactly supported direct images is natural
-- statement:
--   For $\varphi:F\to G$, $v^*R^q(j,p)_!\varphi$ followed by the base change map at $G$ equals the base change map at $F$ followed by $R^q(j',p')_!u^*\varphi$.
--   `higherShriekBaseChange j p j' p' hJ hP q` is the base change map $v^*R^q(j,p)_!F\to R^q(j',p')_!u^*F$ for cartesian squares $hJ$ (open parts) and $hP$ (proper parts); `higherShriekBaseChangeLevels` is the same map on the levels $\Lambda_\nu$, followed by $u^*\Lambda\cong\Lambda$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2 (5.2.2.1), p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
omit [Fact ℓ.Prime]

theorem WeilConjectures.Etale.higherShriekBaseChange_naturality (q : ℕ) {F G : SmallEtaleAbelianSheaf U} (φ : F ⟶ G) :
    (smallEtalePullback v).map ((RfShriek.higher j p q).map φ) ≫
        (higherShriekBaseChange j p j' p' hJ hP q).app G =
      (higherShriekBaseChange j p j' p' hJ hP q).app F ≫
        (RfShriek.higher j' p' q).map ((smallEtalePullback u).map φ) := by sorry
