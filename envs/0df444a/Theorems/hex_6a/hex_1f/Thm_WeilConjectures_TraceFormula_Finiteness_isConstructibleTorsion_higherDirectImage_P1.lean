-- Prove2me | Theorems.hex_6a.hex_1f.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_higherDirectImage_P1
-- name    : WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_higherDirectImage_P1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:23.668158+00:00
-- url     : https://prove2.me/theorems/6a1f0591-93fd-596f-8409-98588d340f78
-- title:
--   Higher direct images of the projective line are constructible
-- statement:
--   Let $K$ be perfect, $A$ of finite type over $K$ and $F$ constructible torsion on $\mathbb P^1_A$ with $nF=0$, $n$ invertible in $A$. Then $R^q\pi_*F$ is constructible torsion for every $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0)
include K hF hn hnF

theorem WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_higherDirectImage_P1 (q : ℕ) :
    IsConstructibleTorsion ((higherDirectImage (P1.π A) q).obj F) := by sorry
