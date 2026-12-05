-- Prove2me | Theorems.hex_79.hex_71.Thm_WeilConjectures_Etale_chartData_fibre
-- name    : WeilConjectures.Etale.chartData_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:57.073172+00:00
-- url     : https://prove2.me/theorems/7971dc05-d9fa-5865-b9af-f26e4142bc7e
-- title:
--   Fibre of line chart data at a $K$-point of the base
-- statement:
--   Let $K$ be a field, $B$ a finitely generated $K$-algebra, $\varphi:B\to K$ a $K$-point, $X$ Noetherian, $x:X\to\operatorname{Spec}B$, $u,v:X\to\mathbb A^1_B$ flat quasi-finite charts of finite presentation over $x$ with finite models $a_u,a_v$ and a locally projective model $c$ of $x$. Then there exist the base change $g':\mathbb P^1_K\to\mathbb P^1_B$ (with cartesian squares for $\mathbb A^1\subset\mathbb P^1\to\operatorname{Spec}$), a Noetherian $X_s$ with $v_X:X_s\to X$, flat quasi-finite charts $u_s,v_s:X_s\to\mathbb A^1_K$ of finite presentation over $x_s$, finite locally projective models $a_{u,s},a_{v,s}$ and a locally projective model $c_s$, such that the open and proper squares of each model are cartesian over $\operatorname{Spec}\varphi$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.26.8 (tag 01U9), p. 47, and Lemma 29.22.4 (tag 01TS), p. 41; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.44.9 (tag 02V6, base change of a locally projective morphism), p. 103. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chartData_fibre {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (φ : B →ₐ[K] K) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial B))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of B)} (hu : u ≫ (P1.ιU B ≫ P1.π B) = x) (hv : v ≫ (P1.ιU B ≫ P1.π B) = x)
    (au : Model u) [IsFinite au.p] (av : Model v) [IsFinite av.p]
    (c : Model x) (hc : LocallyProjective K c.p) :
    ∃ (g' : P1 K ⟶ P1 B) (_ : IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) (P1.ιU K) (P1.ιU B) g')
      (_ : IsPullback g' (P1.π K) (P1.π B) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
      (Xs : Scheme.{0}) (vX : Xs ⟶ X) (us vs : Xs ⟶ Spec (.of (Polynomial K)))
      (xs : Xs ⟶ Spec (.of K)) (aus : Model us) (avs : Model vs) (cs : Model xs)
      (vPu : aus.P ⟶ au.P) (vPv : avs.P ⟶ av.P) (vPc : cs.P ⟶ c.P),
      TopologicalSpace.NoetherianSpace Xs ∧
      Flat us ∧ LocallyOfFinitePresentation us ∧ LocallyQuasiFinite us ∧
      Flat vs ∧ LocallyOfFinitePresentation vs ∧ LocallyQuasiFinite vs ∧
      IsFinite aus.p ∧ LocallyProjective K aus.p ∧ IsFinite avs.p ∧ LocallyProjective K avs.p ∧
      LocallyProjective K cs.p ∧ us ≫ (P1.ιU K ≫ P1.π K) = xs ∧ vs ≫ (P1.ιU K ≫ P1.π K) = xs ∧
      IsPullback vX aus.j au.j vPu ∧ IsPullback vPu aus.p au.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) ∧
      IsPullback vX avs.j av.j vPv ∧ IsPullback vPv avs.p av.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) ∧
      IsPullback vX cs.j c.j vPc ∧ IsPullback vPc cs.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by sorry
