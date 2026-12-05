-- Prove2me | Theorems.hex_ae.hex_c6.Thm_WeilConjectures_Etale_exact_of_sections
-- name    : WeilConjectures.Etale.exact_of_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:23.335097+00:00
-- url     : https://prove2.me/theorems/aec655a6-8b34-52f2-b47a-1c8149c70665
-- title:
--   A short complex of sheaves exact on sections is exact
-- statement:
--   Let $S:A\to B\to C$ be a short complex of abelian sheaves on a site (universe $u$) with $A\to B$ injective on sections and exactness on sections at $B$. Then $S$ is exact.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
variable (S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1}))
  (hinj : ∀ Y, Function.Injective (S.f.hom.app (op Y)))
  (hex : ∀ Y (g : ToType (S.X₂.obj.obj (op Y))), S.g.hom.app (op Y) g = 0 →
    ∃ f, S.f.hom.app (op Y) f = g)
include hinj hex

theorem WeilConjectures.Etale.exact_of_sections : S.Exact := by sorry
