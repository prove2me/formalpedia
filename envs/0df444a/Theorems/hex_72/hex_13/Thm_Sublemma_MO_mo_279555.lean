-- Prove2me | Theorems.hex_72.hex_13.Thm_Sublemma_MO_mo_279555
-- name    : Sublemma.MO.mo_279555
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:03.844832+00:00
-- url     : https://prove2.me/theorems/7213c9cb-d5f5-5bc0-a3f2-b5d81418a74a
-- title:
--   The Cartan calculation for the dual-number example
-- statement:
--   # The Cartan calculation for the dual-number example
--
--   Source: https://mathoverflow.net/questions/279555
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   For the dual numbers, represent the regular module by a nilpotent
--   two-by-two block and the simple module by the zero block of size
--   one. The intertwiner spaces have two, one, one, and one independent
--   coordinates, respectively. We verify the three non-scalar space
--   descriptions and the determinant of the resulting Cartan matrix.
-- source:
--   https://mathoverflow.net/questions/279555

import Mathlib
import Definitions.hex_ee.hex_9c.Def_Sublemma_Rem_mo_279555

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_279555 : ∀ (K : Type*) [Field K],
    (∀ M : Matrix (Fin 2) (Fin 2) K, M*nilpotent K = nilpotent K*M ↔
      ∃! p : K × K, M = !![p.1,p.2;0,p.1]) ∧
    (∀ v : Fin 2 → K, (nilpotent K).mulVec v = 0 ↔ ∃! a : K, v = ![a,0]) ∧
    (∀ v : Fin 2 → K, Matrix.vecMul v (nilpotent K) = 0 ↔ ∃! a : K, v = ![0,a]) ∧
    (!![2,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by sorry
end Sublemma.MO
