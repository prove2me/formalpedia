-- Prove2me | Theorems.hex_62.hex_59.Thm_WeilConjectures_Etale_genTermIso_pullback
-- name    : WeilConjectures.Etale.genTermIso_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:13:01.252998+00:00
-- url     : https://prove2.me/theorems/6259480f-79d6-5f51-a159-95ff95528400
-- title:
--   Pullback of the generator of the final object
-- statement:
--   Let $w:X'\to X$ and $N\in\mathbb N$, and identify the generator sheaf of the final object $X\to X$ with the constant sheaf $\mathbb Z/N$. For a map $e:w^*(\mathbb Z/N)_X\to(\mathbb Z/N)_{X\times_XX'}$ compatible with the canonical sections and any $m:X\times_XX'\to X'$ over $X'$, $w^*$ of the identification for $X$ followed by $w^*(\mathbb Z/N)\cong\mathbb Z/N$ equals $e$ followed by the map induced by $m$ and the identification for $X'$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSucc (genTermIso)

theorem WeilConjectures.Etale.genTermIso_pullback {X X' : Scheme.{0}} (w : X' ⟶ X) (N : ℕ)
    (e : (smallEtalePullback w).obj (genSheaf (termObj X) N) ⟶
      genSheaf ((smallEtaleBaseChange w).obj (termObj X)) N)
    (he : (smallEtalePullback w).map (freeToGen N (termObj X)) ≫ e =
      (pullbackFreeIso w (termObj X)).hom ≫ freeToGen N ((smallEtaleBaseChange w).obj (termObj X)))
    (m : (smallEtaleBaseChange w).obj (termObj X) ⟶ termObj X') :
    (smallEtalePullback w).map (genTermIso X N).hom ≫ (constIso w (zmodAb N)).hom =
      e ≫ genHomOf N m ≫ (genTermIso X' N).hom := by sorry
