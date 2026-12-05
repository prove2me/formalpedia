-- Prove2me | Theorems.hex_a3.hex_a8.Thm_WeilConjectures_TraceFormula_Finiteness_injective_secVal
-- name    : WeilConjectures.TraceFormula.Finiteness.injective_secVal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:22:17.642189+00:00
-- url     : https://prove2.me/theorems/a3a8c4f2-68a1-5d75-a43b-b2c447cc67ab
-- title:
--   Sections over a trivializing extension are determined by their value
-- statement:
--   For $M/E$ finite Galois and an isomorphism $e$ of $N|_{\operatorname{Spec}M}$ with the constant sheaf $A$, the map `secVal E M e` from sections of $N$ over $\operatorname{Spec}M$ to $A$ is injective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
variable {A : Ab.{1}} {N : SmallEtaleAbelianSheaf (SpecK E)}
  (e : (restr (jM E M)).obj N ≅ LC A)

theorem WeilConjectures.TraceFormula.Finiteness.injective_secVal : Function.Injective (secVal E M e) := by sorry
