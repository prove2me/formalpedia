-- Prove2me | Theorems.hex_d9.hex_f7.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isIntegral_CL
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_CL
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:11.893079+00:00
-- url     : https://prove2.me/theorems/d9f76c98-ece9-59fb-afac-6b32ce367587
-- title:
--   Generic integrality on the generic fibre of the chart
-- statement:
--   Let $B_0, C_0$ be domains with $C_0$ étale over $B_0[X]$, $g_0$ a unit in $C_0$ and every element of $C_0$ integral over $B_0[X]$ after multiplying by a power of $g_0$. Then every $d$ in `CL B0 C0` becomes integral over $\operatorname{Frac}(B_0)[X]$ after multiplying by a power of $g_0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial TensorProduct
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Polynomial.algebra
variable (B0 : Type) [CommRing B0] [IsDomain B0] (C0 : Type) [CommRing C0] [IsDomain C0]
  [Algebra B0[X] C0] [Algebra.Etale B0[X] C0]
local notation "LL" => FractionRing B0
variable (g0 : B0[X]) (hu : IsUnit (algebraMap B0[X] C0 g0))
  (hi : ∀ c : C0, ∃ n : ℕ, IsIntegral B0[X] (algebraMap B0[X] C0 g0 ^ n * c))
include hi

theorem WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_CL (d : CL B0 C0) :
    ∃ n : ℕ, IsIntegral LL[X] (algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n * d) := by sorry
