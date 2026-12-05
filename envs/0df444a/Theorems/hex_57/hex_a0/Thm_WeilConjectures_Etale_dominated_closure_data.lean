-- Prove2me | Theorems.hex_57.hex_a0.Thm_WeilConjectures_Etale_dominated_closure_data
-- name    : WeilConjectures.Etale.dominated_closure_data
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:29.281132+00:00
-- url     : https://prove2.me/theorems/57a01212-05ef-56de-be74-53550ab94aeb
-- title:
--   The scheme-theoretic closure of a dominating model is again a dominating model
-- statement:
--   Let $K$ be a field, $j:X\to P$ an open immersion, $u:X\to T$ a quasi-compact open immersion, $a:T\to P$ proper and locally projective with $a\circ u=j$, and $T$ locally of finite type over $K$. Let $\bar T=\operatorname{im}(u)$ be the scheme-theoretic image of $u$, with $u':X\to\bar T$ and $\iota:\bar T\to T$. Then the squares $\iota\circ u'=u$ and $(a\iota)\circ u'=j$ over $1_X$ are cartesian, and $\iota$ and $a\iota$ are locally projective over $K$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4–5.1.6, pp. 215–216, and 3.3.2, p. 195; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10, and Lemma 29.7.7 (tag 01RG), p. 13. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.dominated_closure_data {K : Type} [Field K] {X P T : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (u : X ⟶ T) [IsOpenImmersion u] [QuasiCompact u] (a : T ⟶ P) [IsProper a]
    (ha : LocallyProjective K a) (hua : u ≫ a = j) (gT : T ⟶ Spec (.of K)) [LocallyOfFiniteType gT] :
    IsPullback u.toImage (𝟙 X) u.imageι u ∧ IsPullback u.toImage (𝟙 X) (u.imageι ≫ a) j ∧
      LocallyProjective K u.imageι ∧ LocallyProjective K (u.imageι ≫ a) := by sorry
