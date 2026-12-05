-- Prove2me | Theorems.hex_a9.hex_80.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_suppIn
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_suppIn
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:11:08.01795+00:00
-- url     : https://prove2.me/theorems/a98003d0-c118-59bc-bd23-bb8b8093702a
-- title:
--   Sheaves supported at finitely many closed points of a curve have no higher cohomology
-- statement:
--   Let $X$ be integral and smooth of relative dimension 1 over an algebraically closed field, and $S$ a finite set of closed points. For every abelian étale sheaf $T$ supported in $S$ (`SuppIn T S`), $H^{q+1}(X,T)=0$ for all $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_71.hex_78.Def_WeilConjectures_TraceFormula_FinitenessCdCurveFinSupp

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}}
variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
include c

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_suppIn [IsAlgClosed k] (S : Finset X)
    (hS : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∀ T : SmallEtaleAbelianSheaf X, SuppIn T S → ∀ q, Subsingleton (T.H (q + 1)) := by sorry
