-- Prove2me | Theorems.hex_99.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_projectiveLine_const_two_baseChange
-- name    : WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLine_const_two_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:14.714817+00:00
-- url     : https://prove2.me/theorems/991a22f0-e210-5fe9-bcf3-844574797c00
-- title:
--   Base change for R² of the projective line
-- statement:
--   For $A\to B$ of finite type over perfect fields and $m$ invertible in $A$, the base change map $g^*R^2\pi_*(\mathbb Z/m)\to R^2\pi'_*(\mathbb Z/m)$ for $\mathbb P^1_B\to\mathbb P^1_A$ is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
attribute [local instance] ULift.algebra'
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLine_const_two_baseChange (K L : Type) [Field K] [Field L] [PerfectField K] [PerfectField L]
    {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
    [Algebra.FiniteType K A] [Algebra.FiniteType L B]
    {g' : P1 B ⟶ P1 A} {g : Spec (.of B) ⟶ Spec (.of A)}
    (h : IsPullback g' (P1.π B) (P1.π A) g) (m : ℕ) [NeZero m] (hm : IsUnit (m : A)) :
    IsIso (higherDirectImageBaseChange h 2 (constZN (P1 A) m)) := by sorry
