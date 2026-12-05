-- Prove2me | Theorems.hex_bf.hex_b2.Thm_WeilConjectures_Etale_diesLocally_of_subsingleton_milnor
-- name    : WeilConjectures.Etale.diesLocally_of_subsingleton_milnor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:52.134894+00:00
-- url     : https://prove2.me/theorems/bfb213d3-8ea1-576c-96b2-d6f13ac130e7
-- title:
--   Vanishing on the Milnor fibre gives local vanishing
-- statement:
--   For $t:\operatorname{Spec}K\to\operatorname{Spec}A$, $f:X\to\operatorname{Spec}A$ and a geometric point $a:\operatorname{Spec}\Omega\to X$, the Milnor fibre ring (Lean `milnorRing t f a`) is the colimit of $\Gamma(N,\mathcal O)\otimes_AK$ over the étale neighbourhoods $N$ of $a$, i.e. $\mathcal O^{sh}_{X,a}\otimes_AK$; `DiesLocally t f a Λ v` says that for every étale neighbourhood $N\to X$ of $a$, every class in $H^v(N\times_AK,\Lambda)$ vanishes on $N'\times_AK$ for some étale neighbourhood $N'\to N$ of $a$. If $H^v(\operatorname{Spec}(\texttt{milnorRing}\,t\,f\,a),\Lambda)$ has at most one element, then `DiesLocally t f a Λ v` holds.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity (passage from I 7.7 to the main theorem), pp. 147–148 (PDF pp. 163–164). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.3 (tag 09YQ), p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

theorem WeilConjectures.Etale.diesLocally_of_subsingleton_milnor (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (milnorRing t f a)) (const _ Λ) v)) :
    DiesLocally t f a Λ v := by sorry
