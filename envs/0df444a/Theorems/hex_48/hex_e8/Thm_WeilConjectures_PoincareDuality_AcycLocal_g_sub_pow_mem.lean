-- Prove2me | Theorems.hex_48.hex_e8.Thm_WeilConjectures_PoincareDuality_AcycLocal_g_sub_pow_mem
-- name    : WeilConjectures.PoincareDuality.AcycLocal.g_sub_pow_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:11:56.088231+00:00
-- url     : https://prove2.me/theorems/48e8a514-d773-5218-a634-ec1e9232d7d7
-- title:
--   A monic polynomial is a power modulo the maximal ideal
-- statement:
--   Over $A_1=A[X]/(g)$, with $r$ the class of $X$, $g-(X-r)^d$ has coefficients in $\mathfrak m_AA_1$ for some $d$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_a6.Def_WeilConjectures_PoincareDuality_AcycLocalA1

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct
variable {A : Type} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  (P : Ideal A[X]) [hPm : P.IsMaximal] (hP : P.comap C = maximalIdeal A)
variable (g : A[X]) (hg : g.Monic)
  (hgm : letI := kxAlg P hP; g.map (residue A) = minpoly (ResidueField A) (xbar P))
include hgm

theorem WeilConjectures.PoincareDuality.AcycLocal.g_sub_pow_mem : ∃ d : ℕ, g.map (algebraMap A (A1 g)) - (X - C (AdjoinRoot.root g)) ^ d ∈
    ((maximalIdeal A).map (algebraMap A (A1 g))).map C := by sorry
