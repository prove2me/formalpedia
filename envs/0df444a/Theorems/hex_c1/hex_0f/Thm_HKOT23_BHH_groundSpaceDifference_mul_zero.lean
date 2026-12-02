-- Prove2me | Theorems.hex_c1.hex_0f.Thm_HKOT23_BHH_groundSpaceDifference_mul_zero
-- name    : HKOT23.BHH.groundSpaceDifference_mul_zero
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:02.690473+00:00
-- url     : https://prove2.me/theorems/c10f2eae-6a63-580b-bcc8-c47b1a1a60c7
-- title:
--   Different nested ground-space differences have zero product
-- statement:
--   Let $E$ be a complex normed space and $G_n:E\to E$ bounded linear operators satisfying $G_iG_j=G_jG_i=G_j$ whenever $i\le j$. Set $D_i=G_i-G_{i+1}$. For any distinct natural numbers $i,j$,
--   $$D_iD_j=0.$$
--   No self-adjointness assumption is needed for this algebraic identity.
--
--   When the $G_i$ are self-adjoint ground projections, this gives the orthogonality of martingale differences.
-- source:
--   Local proved source: [Solutions/HKOT23NachtergaeleDifferences.lean, lines 22–39](/home/krivi/internship/lean/Solutions/HKOT23NachtergaeleDifferences.lean:22) (source module Solutions.HKOT23NachtergaeleDifferences). Local nested-projection difference identity for the Nachtergaele martingale argument; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.groundSpaceDifference_mul_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : ℕ → E →L[ℂ] E)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (i j : ℕ) (hij : i ≠ j) :
    HKOT23.BHH.groundSpaceDifference G i*HKOT23.BHH.groundSpaceDifference G j=0 := by sorry
