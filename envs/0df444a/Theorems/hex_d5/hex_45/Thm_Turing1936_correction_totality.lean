-- Prove2me | Theorems.hex_d5.hex_45.Thm_Turing1936_correction_totality
-- name    : Turing1936.correction_totality
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:07.616767+00:00
-- url     : https://prove2.me/theorems/d5459575-1e6f-5d12-8946-bbd5cb04aedd
-- title:
--   Correction — the modified correspondence leaves the computable numbers unaltered
-- statement:
--   The real numbers which the modified correspondence $i\,1^n\,0\,c_1c_2\dots\mapsto(2i-1)n+\sum_{r\ge1}(2c_r-1)(2/3)^r$ attaches to the computable sequences of this form are exactly the computable numbers of §2.
--
--   Differences from the source:
--   - reading: 'the totality of computable numbers being left unaltered' → {modVal s : s computable of the form i 1ⁿ 0 …} = {x : ComputableNumber x}; reason: the totality is the set of numbers attached to computable sequences
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 43, Correction: the modified correspondence leaves the computable numbers unaltered, p. 546

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.correction_totality`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Correction (Proc. LMS (2) 43, p. 546): the modified correspondence leaves the totality of
computable numbers unaltered: the real numbers attached, by
`i 1ⁿ 0 c₁ c₂ … ↦ (2i − 1)n + Σ_{r ≥ 1} (2c_r − 1)(2/3)^r`, to the computable sequences of this
form are exactly the computable numbers. -/
theorem correction_totality :
    {x : ℝ | ∃ s : ℕ → Bool, ComputableSeq s ∧ HasModForm s ∧ modVal s = x} =
      {x : ℝ | ComputableNumber x} := by sorry

end Turing1936
