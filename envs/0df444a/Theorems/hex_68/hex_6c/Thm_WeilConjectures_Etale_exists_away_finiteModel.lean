-- Prove2me | Theorems.hex_68.hex_6c.Thm_WeilConjectures_Etale_exists_away_finiteModel
-- name    : WeilConjectures.Etale.exists_away_finiteModel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:20.087006+00:00
-- url     : https://prove2.me/theorems/686c1732-bdec-5792-a9e0-49af369207ec
-- title:
--   A quasi-finite flat chart has, locally, a finite locally projective model
-- statement:
--   Let $B$ be a finitely generated algebra over a field $K$, $h:K[x_1,\dots,x_d]\to B$ a $K$-algebra map whose spectrum is flat, quasi-finite and of finite presentation (`ChartGood`), and $q$ a prime of $B$. Then there is $s\in B\setminus q$ and a model $a$ (open immersion followed by a proper map) of the composite $\operatorname{Spec}B_s\to\operatorname{Spec}B\to\mathbb A^d_K$ whose proper part $a.p$ is finite and locally projective over $K$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Theorem 10.123.12 (Zariski's Main Theorem, tag 00Q9), p. 301; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.exists_away_finiteModel (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {d : ℕ} (h : MvPolynomial (Fin d) K →ₐ[K] B) (hh : ChartGood h) (q : PrimeSpectrum B) :
    ∃ s : B, s ∉ q.asIdeal ∧ ∃ a : Model (Spec.map (CommRingCat.ofHom
        ((IsScalarTower.toAlgHom K B (Localization.Away s)).comp h).toRingHom)),
      IsFinite a.p ∧ LocallyProjective K a.p := by sorry
