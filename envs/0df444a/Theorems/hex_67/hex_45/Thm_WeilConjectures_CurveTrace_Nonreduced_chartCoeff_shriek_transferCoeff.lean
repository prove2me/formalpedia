-- Prove2me | Theorems.hex_67.hex_45.Thm_WeilConjectures_CurveTrace_Nonreduced_chartCoeff_shriek_transferCoeff
-- name    : WeilConjectures.CurveTrace.Nonreduced.chartCoeff_shriek_transferCoeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:33:42.92526+00:00
-- url     : https://prove2.me/theorems/6745ce87-1515-5c79-8018-386d8c9f23be
-- title:
--   Chart coefficients followed by the transfer coefficients
-- statement:
--   Let $u:X\to A$, $\iota:A\to P$ an open immersion, $j:X\to\Gamma$, $p:\Gamma\to P$ with $pj=\iota u$, $M$ an abelian group, $n\in\mathbb N$ and $\theta:M_A\to\mu_{A,n}$. Then `chartCoeff u ι j p h M` followed by $(pj)^*(\iota_!\theta)$ and by `transferCoeff u ι j p h n` equals the inverse of $u^*M_A\cong M_X$, followed by $u^*\theta$ and the restriction $u^*\mu_{A,n}\to\mu_{X,n}$ (`muRestriction`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.1, p. 306. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.chartCoeff_shriek_transferCoeff {X Γ A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι]
    (j : X ⟶ Γ) (p : Γ ⟶ P) (h : j ≫ p = u ≫ ι) (M : Ab.{1}) (n : ℕ)
    (θ : (constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M ⟶ mu A n) :
    chartCoeff u ι j p h M ≫ (smallEtalePullback (j ≫ p)).map ((shriek ι).map θ) ≫
        transferCoeff u ι j p h n =
      (smallEtalePullbackConstantIso u).inv.app M ≫ (smallEtalePullback u).map θ ≫ muRestriction u n := by sorry
