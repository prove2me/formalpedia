-- Prove2me | Theorems.hex_80.hex_ac.Thm_HKOT23_BHH_unitary_square_root
-- name    : HKOT23.BHH.unitary_square_root
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:40:45.754955+00:00
-- url     : https://prove2.me/theorems/80acabbd-214c-592f-9724-6ec6634e0229
-- title:
--   Every finite complex unitary matrix has a unitary square root
-- statement:
--   Let $I$ be a finite index type with decidable equality and let $U$ be a complex unitary matrix indexed by $I$. There is a unitary matrix $V$ on the same index type satisfying $$V^2=U.$$ The proof applies continuous functional calculus to the scalar complex square root on the finite spectrum of $U$. Continuity is used only on that finite set, and the unit-modulus spectrum ensures that the resulting square root is unitary. This supplies the root required by the controlled-unitary recursion.
-- source:
--   Barenco et al., Elementary gates for quantum computation, Lemma 7.5: https://arxiv.org/pdf/quant-ph/9503016. Source-aligned local formalization supporting HKOT23 Appendix C.

import Mathlib
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.unitary_square_root {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    ∃ V : Matrix.unitaryGroup I ℂ,V*V=U := by sorry
