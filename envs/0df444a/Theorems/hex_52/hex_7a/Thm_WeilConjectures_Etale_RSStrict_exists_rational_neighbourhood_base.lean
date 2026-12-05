-- Prove2me | Theorems.hex_52.hex_7a.Thm_WeilConjectures_Etale_RSStrict_exists_rational_neighbourhood_base
-- name    : WeilConjectures.Etale.RSStrict.exists_rational_neighbourhood_base
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:30.142848+00:00
-- url     : https://prove2.me/theorems/527a358c-e99e-5e0b-b412-8b1b20753cf6
-- title:
--   The point over a closed point after base change to the strict henselization
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be algebraically closed, $B$ a finitely generated $K$-algebra, $e:W\to X$ an open immersion, $j_0:W_0\to W$ étale, $w_0\in W_0$ a closed point and $s:\operatorname{Spec}K\to\operatorname{Spec}B$ a $K$-point (a section of $\operatorname{Spec}B\to\operatorname{Spec}K$) with $w_0$ over $s$. Then there is a $K$-point $a$ of $W_{0,\mathcal O^{sh}}=W_0\times_{\operatorname{Spec}B}\operatorname{Spec}\mathcal O^{sh}$ over $w_0$, and it is the only point of $W_{0,\mathcal O^{sh}}$ lying over $w_0$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 155.2 (tag 04GP), p. 421. Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 17.5 (tag 01JT), p. 32. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Theorem 34.1 (tag 00FV), p. 68. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.RSStrict.exists_rational_neighbourhood_base
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _)
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) :
    let φ := algebraMap B (OSh s)
    ∃ a : Spec (.of K) ⟶ bcW₀ D e j₀ φ,
      pullback.fst j₀ _ (a default) = w₀ ∧
        ∀ y : bcW₀ D e j₀ φ, pullback.fst j₀ _ y = w₀ → y = a default := by sorry
