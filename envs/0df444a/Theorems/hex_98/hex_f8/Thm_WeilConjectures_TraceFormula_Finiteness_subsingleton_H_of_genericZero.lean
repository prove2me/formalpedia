-- Prove2me | Theorems.hex_98.hex_f8.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_genericZero
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_genericZero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:10:28.808345+00:00
-- url     : https://prove2.me/theorems/98f8ae0a-2298-56b5-b782-c1d9880dce80
-- title:
--   A curve has no higher cohomology for sheaves supported at closed points
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral, quasi-compact, quasi-separated scheme, smooth of relative dimension 1 over $k$. If every geometric stalk of $R$ at the generic point vanishes (`GenericZero X R`), then $H^{q+1}(X,R)=0$ for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC), p. 156 ($H^q(X,F)=0$ for $q>2$, a curve over an algebraically closed field, $F$ torsion). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_07.hex_11.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupport

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}}
variable (R : SmallEtaleAbelianSheaf X)
variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
set_option maxHeartbeats 800000
include c

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_genericZero [IsAlgClosed k] [CompactSpace X] [QuasiSeparatedSpace X]
    (hR : GenericZero X R) (q : ℕ) : Subsingleton (R.H (q + 1)) := by sorry
