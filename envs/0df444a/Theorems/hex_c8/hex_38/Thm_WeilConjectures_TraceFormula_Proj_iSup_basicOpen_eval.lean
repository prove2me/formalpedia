-- Prove2me | Theorems.hex_c8.hex_38.Thm_WeilConjectures_TraceFormula_Proj_iSup_basicOpen_eval
-- name    : WeilConjectures.TraceFormula.Proj.iSup_basicOpen_eval
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:28:02.376519+00:00
-- url     : https://prove2.me/theorems/c8384d2b-7922-58ae-905b-08ecd5a39d07
-- title:
--   Evaluations of a polynomial at many points cover
-- statement:
--   Let $v_0,\dots,v_n$ be sections over $V$ whose non-vanishing loci cover $V$, and $\lambda_0,\dots,\lambda_{n+1}$ sections with invertible pairwise differences. Then the non-vanishing loci of $\sum_jv_j\lambda_t^j$ cover $V$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.TraceFormula.Proj.iSup_basicOpen_eval {T : Scheme.{0}} {V : T.Opens} {n : ℕ} (v : Fin (n + 1) → Γ(T, V))
    (hv : ⨆ j, T.basicOpen (v j) = V) (lam : Fin (n + 2) → Γ(T, V))
    (hlam : ∀ s t, s ≠ t → IsUnit (lam s - lam t)) :
    ⨆ t, T.basicOpen ((vecPoly v).eval (lam t)) = V := by sorry
