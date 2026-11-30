-- Prove2me | Theorems.hex_53.hex_99.Thm_HKOT23_GKKT_tensorPower_posSemidef
-- name    : HKOT23.GKKT.tensorPower_posSemidef
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:22:42.862131+00:00
-- url     : https://prove2.me/theorems/539947c3-9e77-5808-b279-1daa2c4a7ee0
-- title:
--   Tensor powers preserve positive semidefiniteness
-- statement:
--   Let A be a positive semidefinite complex d-by-d matrix, and let r be any natural number. Its r-fold tensor power, indexed by words of length r over the computational basis, is positive semidefinite. The zero-fold tensor power is the identity on the one-dimensional empty-word space. This supporting identity is used in the Haar moment calculations of GKKT20 Lemma 4.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
open scoped ComplexOrder
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.GKKT.tensorPower_posSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (r : ℕ) : (tensorPower A r).PosSemidef := by sorry
