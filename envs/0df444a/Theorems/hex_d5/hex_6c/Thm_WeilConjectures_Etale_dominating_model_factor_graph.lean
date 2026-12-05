-- Prove2me | Theorems.hex_d5.hex_6c.Thm_WeilConjectures_Etale_dominating_model_factor_graph
-- name    : WeilConjectures.Etale.dominating_model_factor_graph
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:06:34.213265+00:00
-- url     : https://prove2.me/theorems/d56c5732-7870-575b-b556-165e5f718e4f
-- title:
--   A common dominating model of two models factors through their compactification graph
-- statement:
--   Let $K$ be a field, $(j,p)$ and $(k,q)$ two models of $X\to S$ with locally projective proper parts ($S$ of finite type over $K$ through $w$, $X$ Noetherian), $G$ their compactification graph (`lerayCompactificationGraph w j p k q (𝟙 X)`), and $(u,a,b)$ a common model: $u:X\to T$ a quasi-compact open immersion, $a:T\to P$ proper and locally projective, $b:T\to Q$, with $pa=qb$, $au=j$, $bu=k$. Then there is $r:\operatorname{im}(u)\to G.T$, proper and locally projective, with $r\circ u'=G.u$, $G.a\circ r=a\iota$, $G.b\circ r=b\iota$ (where $u':X\to\operatorname{im}(u)$, $\iota:\operatorname{im}(u)\to T$), and the square $r\circ u'=G.u$ over $1_X$ cartesian.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.1 (tag 01R6, scheme theoretic image), p. 9; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.7.7 (tag 01RG), p. 13; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Proposition 3.2.6, p. 193. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.dominating_model_factor_graph {K : Type} [Field K] {X P Q S T : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = (𝟙 X ≫ k) ≫ q)
    (u : X ⟶ T) [IsOpenImmersion u] [QuasiCompact u] (a : T ⟶ P) [IsProper a] (b : T ⟶ Q)
    (ha : LocallyProjective K a) (hab : a ≫ p = b ≫ q) (hua : u ≫ a = j) (hub : u ≫ b = k) :
    ∃ r : u.image ⟶ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).T,
      IsProper r ∧ LocallyProjective K r ∧
      u.toImage ≫ r = (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).u ∧
      r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).a = u.imageι ≫ a ∧
      r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).b = u.imageι ≫ b ∧
      IsPullback u.toImage (𝟙 X) r (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h).u := by sorry
