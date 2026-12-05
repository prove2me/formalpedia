-- Prove2me | Theorems.hex_5c.hex_9d.Thm_WeilConjectures_Etale_c13_Co
-- name    : WeilConjectures.Etale.c13_Co
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:18.459845+00:00
-- url     : https://prove2.me/theorems/5c9d9cfe-7681-5720-8c33-1b632224cd25
-- title:
--   Coherence of composites of pushforwards through a clopen extension by zero
-- statement:
--   Let $a:A\to B$ be an open and closed immersion, $b:B\to C$, $c:C\to D$, $d:D\to E$ and $\Lambda$ a sheaf on $A$. The composite of pushforward identifications $(a((bc)d))_*\Lambda\cong\cdots\cong((ab)(cd))_*\Lambda$ passing through $a_!=a_*$ equals the direct identification.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (a), p. 216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib
import Definitions.hex_b5.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKVerticalPushComp

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.c13_Co {A B C D E : Scheme.{0}} (a : A ⟶ B) [IsOpenImmersion a] [IsClosedImmersion a]
    (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) {g : A ⟶ E} (e : g = a ≫ ((b ≫ c) ≫ d))
    (e2 : g = (a ≫ b) ≫ (c ≫ d)) (Λ : SmallEtaleAbelianSheaf A) :
    pushEq e Λ ≫ (PC a ((b ≫ c) ≫ d)).inv.app Λ ≫
      (PF ((b ≫ c) ≫ d)).map ((ShriekFin.clopenIso a).inv.app Λ) ≫
      (PC (b ≫ c) d).inv.app ((shriek a).obj Λ) ≫ (PF d).map ((PC b c).inv.app ((shriek a).obj Λ)) ≫
      (PC c d).hom.app ((PF b).obj ((shriek a).obj Λ)) ≫
      (PF (c ≫ d)).map ((PF b).map ((ShriekFin.clopenIso a).hom.app Λ) ≫ (PC a b).hom.app Λ) =
    pushEq e2 Λ ≫ (PC (a ≫ b) (c ≫ d)).inv.app Λ := by sorry
