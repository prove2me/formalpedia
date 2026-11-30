-- Prove2me | Theorems.hex_5e.hex_2a.Thm_Spinor_negativeChiral_zero_eq_oddExteriorSubmodule
-- name    : Spinor.negativeChiral_zero_eq_oddExteriorSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:20:02.541403+00:00
-- url     : https://prove2.me/theorems/5e2a7a13-d51c-5bb2-8ea1-107820bf74ae
-- title:
--   Spinor: negative Chiral zero eq odd Exterior Submodule
-- statement:
--   On the zero-form chosen model `⋀W`, the transported negative-chiral submodule is the explicit
--   odd-degree summand `⋀^odd W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L300-L305
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L300-L305

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
variable [Invertible (2 : K)]
omit [FiniteDimensional K V]

theorem Spinor.negativeChiral_zero_eq_oddExteriorSubmodule :
    negativeChiral (R := K) (M := W) (0 : QuadraticForm K W) =
      oddExteriorSubmodule (K := K) W := by sorry
