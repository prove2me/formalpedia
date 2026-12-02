-- Prove2me | Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
-- name    : HKOT23.BHH.spectralSupport_mul
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:32:20.701831+00:00
-- url     : https://prove2.me/theorems/9744e5db-6dc5-5e32-a50e-bf135897834b
-- title:
--   The spectral-support projection acts identically on a Hermitian matrix
-- statement:
--   Let $I$ be a finite set and let $A\in M_I(\mathbb C)$ be Hermitian. Let $S_A=\operatorname{spectralSupport}(A)$ be its spectral projection onto the sum of nonzero eigenspaces. Then
--   $$S_AA=A.$$
--
--   This identifies the support projection with the identity on the range when proving frame-range and projection identities.
-- source:
--   Local proved source: [Solutions/HKOT23BHHSupportRange.lean, lines 9–27](/home/krivi/internship/lean/Solutions/HKOT23BHHSupportRange.lean:9) (source module Solutions.HKOT23BHHSupportRange). BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.spectralSupport_mul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : HKOT23.BHH.spectralSupport A hA*A=A := by sorry
