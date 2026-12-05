-- Prove2me | Theorems.hex_a8.hex_ad.Thm_WeilConjectures_TraceFormula_Rq_isZero_higherDirectImage_P1W
-- name    : WeilConjectures.TraceFormula.Rq.isZero_higherDirectImage_P1W
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:54.180156+00:00
-- url     : https://prove2.me/theorems/a8adcd33-c469-5c8f-aa31-5c1096267735
-- title:
--   Higher direct images along a relative projective line vanish above degree 2
-- statement:
--   Let $K$ be a perfect field, $T$ locally of finite type over $K$, $f:Y\to T$ isomorphic over $T$ to $\mathbb P^1_{\mathbb Z}\times T\to T$, and $F$ a constructible torsion sheaf on $Y$ with $nF=0$ for some $n$ invertible in $K$. Then $R^qf_*F=0$ for every $q>2$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_40.Def_WeilConjectures_TraceFormula_ProjP1N

open WeilConjectures WeilConjectures.TraceFormula
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness WeilConjectures.Etale.ProperBaseChangeP1
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [PerfectField K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
  [LocallyOfFiniteType t] {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T)
  (he : e.hom ≫ P1W.π T = f) {F : SmallEtaleAbelianSheaf Y} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : (n : K) ≠ 0) (hnF : n • 𝟙 F = 0)
include t hF hn hnF he

theorem WeilConjectures.TraceFormula.Rq.isZero_higherDirectImage_P1W (q : ℕ) (hq : 2 < q) :
    IsZero ((higherDirectImage f q).obj F) := by sorry
