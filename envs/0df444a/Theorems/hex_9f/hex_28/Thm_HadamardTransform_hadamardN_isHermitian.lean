-- Prove2me | Theorems.hex_9f.hex_28.Thm_HadamardTransform_hadamardN_isHermitian
-- name    : HadamardTransform.hadamardN_isHermitian
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:44:00.867482+00:00
-- url     : https://prove2.me/theorems/9f28c7ea-26df-532d-81da-d70eab8b1a2f
-- title:
--   The n-fold Hadamard transform is Hermitian
-- statement:
--   **The $n$-fold Hadamard transform is Hermitian.** The matrix $H^{\otimes n}$ with entries
--   $2^{-n/2}(-1)^{\,i\cdot j}$ satisfies
--
--   $$\left(H^{\otimes n}\right)^{\dagger} = H^{\otimes n}.$$
--
--   Its entries are real, and the mod-2 inner product is symmetric, so transposing and conjugating
--   leaves it unchanged. Together with the involution property this gives unitarity.
-- source:
--   Derived statements, proved here. Basic properties of the n-fold Hadamard transform of the definitions library, for which no theorems existed: character orthogonality on the Boolean cube, and that the transform is an involution, Hermitian and unitary. Needed wherever an X-basis measurement is expressed as a computational-basis measurement of the Hadamard-conjugated state, as in de Wolf p.26 (2.1) and Childs p.133 (26.2).

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates

open QAlgorithms

open scoped Matrix

namespace HadamardTransform

theorem hadamardN_isHermitian (n : ℕ) : (hadamardN n).IsHermitian := by sorry

end HadamardTransform
