-- Prove2me | Theorems.hex_5f.hex_99.Thm_WeilConjectures_Etale_subsingleton_target_of_milnor
-- name    : WeilConjectures.Etale.subsingleton_target_of_milnor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:11.815139+00:00
-- url     : https://prove2.me/theorems/5f99cf0e-b6d6-5132-a4aa-13a8ca3c2109
-- title:
--   Vanishing on the Milnor fibre gives vanishing at the strict henselization
-- statement:
--   For $t:\operatorname{Spec}K\to\operatorname{Spec}A$, $f:X\to\operatorname{Spec}A$ and a geometric point $a:\operatorname{Spec}\Omega\to X$, the Milnor fibre ring (Lean `milnorRing t f a`) is the colimit of $\Gamma(N,\mathcal O)\otimes_AK$ over the étale neighbourhoods $N$ of $a$, i.e. $\mathcal O^{sh}_{X,a}\otimes_AK$; `DiesLocally t f a Λ v` says that for every étale neighbourhood $N\to X$ of $a$, every class in $H^v(N\times_AK,\Lambda)$ vanishes on $N'\times_AK$ for some étale neighbourhood $N'\to N$ of $a$. If $H^v(\operatorname{Spec}(\texttt{milnorRing}\,t\,f\,a),\Lambda)$ has at most one element, then for every étale neighbourhood $N$ of $a$, the cohomology in degree $v$ of the base change of $N\times_AK$ to the strict henselization of $N$ at $a$ (Lean `ShStalk.target`) has at most one element.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity (passage from I 7.7 to the main theorem), pp. 147–148 (PDF pp. 163–164). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.3 (tag 09YQ), p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

theorem WeilConjectures.Etale.subsingleton_target_of_milnor (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (milnorRing t f a)) (const _ Λ) v))
    (N : EtNbhd a) :
    Subsingleton (ShStalk.target N.l (pullback.fst (N.u ≫ f) t) v
      (const (fib t (N.u ≫ f)) Λ)) := by sorry
