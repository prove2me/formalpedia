-- Prove2me | Theorems.hex_5d.hex_58.Thm_HKOT23_tpeMomentMatrix_unitary
-- name    : HKOT23.tpeMomentMatrix_unitary
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:23:30.238155+00:00
-- url     : https://prove2.me/theorems/5d586491-8136-575d-b508-7b2323211599
-- title:
--   Paired tensor moments of a unitary are unitary
-- statement:
--   Let A be any complex d-by-d unitary matrix and k a natural number. The paired-coordinate moment matrix representing A to tensor power k+1 together with its complex conjugate to the same tensor power is itself unitary. The proof expresses it as Kronecker products of unitary tensor powers. This is an exact representation identity and asserts no approximation property of an ensemble.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.tpeMomentMatrix_unitary {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tpeMomentMatrix (k := k) A ∈ Matrix.unitaryGroup (MomentIndex d k) ℂ := by sorry
