-- Prove2me | Theorems.hex_7b.hex_cb.Thm_Spinor_zero_evenOdd_one_eq_oddExteriorSubmodule
-- name    : Spinor.zero_evenOdd_one_eq_oddExteriorSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:00.2678+00:00
-- url     : https://prove2.me/theorems/7bcbe6c7-7dab-58bd-8e58-f8d1ad577686
-- title:
--   Spinor: zero even Odd one eq odd Exterior Submodule
-- statement:
--   For the zero quadratic form on the chosen isotropic space `W`, the abstract odd Clifford parity
--   piece is exactly the explicit odd-degree exterior summand `⋀^odd W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L255-L260
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L255-L260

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
omit [FiniteDimensional K V]

theorem Spinor.zero_evenOdd_one_eq_oddExteriorSubmodule :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K W) 1 =
      oddExteriorSubmodule (K := K) W := by sorry
