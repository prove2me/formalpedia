-- Prove2me | Theorems.hex_9a.hex_76.Thm_WeilConjectures_Etale_exists_changeSecond_data
-- name    : WeilConjectures.Etale.exists_changeSecond_data
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:32.275147+00:00
-- url     : https://prove2.me/theorems/9a76f011-9dcf-5dc6-a198-af957b990e52
-- title:
--   Geometric data for changing the second model of a composite
-- statement:
--   Let $K$ be a field, $(j,p)$ a model of $X\to S$, $(k,q)$ and $(k',q')$ two models of $Y\to S$ ($qk=q'k'$), $f:X\to Y$ with $pj=qkf$, all proper parts locally projective, $X,Y$ Noetherian and everything of finite type over $K$. There exist: a scheme $W$ with an open immersion $u_W:Y\to W$ and proper locally projective $\alpha:W\to Q$, $\beta:W\to Q'$, $q\alpha=q'\beta$, the squares $\alpha u_W=k$, $\beta u_W=k'$ cartesian over $1_Y$; a scheme $T$ with an open immersion $u:X\to T$ and proper locally projective $a:T\to P$, $c:T\to W$ (with $\alpha c$, $\beta c$ locally projective), $au=j$ cartesian over $1_X$, $pa=q\alpha c$; and a scheme $A$ with an open immersion $t:A\to T$, a proper locally projective $r_0:A\to Y$ with $c\,t=u_W r_0$ cartesian, and an open immersion $i_0:X\to A$ with $ti_0=u$, $r_0i_0=f$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4–5.1.6, pp. 215–216, and 3.3.2, p. 195; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Proposition 3.2.6, p. 193. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.exists_changeSecond_data {K : Type} [Field K] {X Y S P Q Q' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (k' : Y ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S) [IsProper q']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [LocallyOfFiniteType (q' ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hq' : LocallyProjective K q')
    (hk : k ≫ q = k' ≫ q') (f : X ⟶ Y) (h : j ≫ p = (f ≫ k) ≫ q) :
    ∃ (W T A : Scheme.{0}) (uW : Y ⟶ W) (α : W ⟶ Q) (β : W ⟶ Q') (u : X ⟶ T) (a : T ⟶ P) (c : T ⟶ W)
      (t : A ⟶ T) (r₀ : A ⟶ Y) (i₀ : X ⟶ A),
      IsOpenImmersion uW ∧ IsProper α ∧ IsProper β ∧ LocallyProjective K α ∧ LocallyProjective K β ∧
      α ≫ q = β ≫ q' ∧ IsPullback uW (𝟙 Y) α k ∧ IsPullback uW (𝟙 Y) β k' ∧
      LocallyOfFiniteType (α ≫ q ≫ w) ∧
      IsOpenImmersion u ∧ IsProper a ∧ IsProper c ∧ LocallyProjective K a ∧ LocallyProjective K c ∧
      LocallyProjective K (c ≫ α) ∧ LocallyProjective K (c ≫ β) ∧ u ≫ a = j ∧ a ≫ p = (c ≫ α) ≫ q ∧
      IsPullback u (𝟙 X) a j ∧
      IsOpenImmersion t ∧ IsProper r₀ ∧ LocallyProjective K r₀ ∧ IsPullback t r₀ c uW ∧
      IsOpenImmersion i₀ ∧ i₀ ≫ t = u ∧ i₀ ≫ r₀ = f := by sorry
