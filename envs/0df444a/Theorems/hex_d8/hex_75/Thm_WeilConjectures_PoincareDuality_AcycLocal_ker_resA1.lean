-- Prove2me | Theorems.hex_d8.hex_75.Thm_WeilConjectures_PoincareDuality_AcycLocal_ker_resA1
-- name    : WeilConjectures.PoincareDuality.AcycLocal.ker_resA1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:12:09.073569+00:00
-- url     : https://prove2.me/theorems/d8759aed-244b-5a20-9a9e-2dc6245562b7
-- title:
--   Kernel of the residue map of A[X]/(g)
-- statement:
--   The kernel of `resA1` $:A[X]/(g)\to A[X]/P$ is $\mathfrak m_A\cdot A[X]/(g)$.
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

theorem WeilConjectures.PoincareDuality.AcycLocal.ker_resA1 : RingHom.ker (resA1 P hP g hgm) = (maximalIdeal A).map (algebraMap A (A1 g)) := by sorry
