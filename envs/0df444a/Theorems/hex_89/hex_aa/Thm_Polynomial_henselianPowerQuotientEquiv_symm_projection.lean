-- Prove2me | Theorems.hex_89.hex_aa.Thm_Polynomial_henselianPowerQuotientEquiv_symm_projection
-- name    : Polynomial.henselianPowerQuotientEquiv_symm_projection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:19:56.88415+00:00
-- url     : https://prove2.me/theorems/89aa3cf0-e953-575a-84e9-5b537b7294e7
-- title:
--   The inverse of `henselianPowerQuotientEquiv` commutes with projections
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $m\le n$, the inverses of `henselianPowerQuotientEquiv` at levels $n$ and $m$ commute with the projections.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianPowerQuotientEquiv_symm_projection
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    {m n : ℕ} (h : m ≤ n) (z : polynomialPowerQuotient R n) :
    henselianPowerProjection R h ((henselianPowerQuotientEquiv R n).symm z) =
      (henselianPowerQuotientEquiv R m).symm (polynomialPowerProjection R h z) := by sorry
