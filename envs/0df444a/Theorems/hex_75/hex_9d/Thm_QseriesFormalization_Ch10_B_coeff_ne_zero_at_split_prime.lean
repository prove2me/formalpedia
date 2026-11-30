-- Prove2me | Theorems.hex_75.hex_9d.Thm_QseriesFormalization_Ch10_B_coeff_ne_zero_at_split_prime
-- name    : QseriesFormalization.Ch10.B_coeff_ne_zero_at_split_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:04.191242+00:00
-- url     : https://prove2.me/theorems/759d2f62-5def-5645-9114-d9dc287d84f8
-- title:
--   Ch10: B coeff ne zero at split prime
-- statement:
--   Legacy certificate-level contribution disjunction.  The unconditional
--   coefficient nonvanishing theorem now lives in `Ch10_PrimeCoefficientTheorem`;
--   this declaration is retained for compatibility with the older conditional
--   interface.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean#L91-L95
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean#L91-L95

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.B_coeff_ne_zero_at_split_prime
    {p : Nat} (sp : SplitPrimeCert p) (c : SectorCert sp.π) :
    Contributes sp.π c ∨
      Contributes (PhiInt.star sp.π) (reflectedSectorCert sp.π c) := by sorry
