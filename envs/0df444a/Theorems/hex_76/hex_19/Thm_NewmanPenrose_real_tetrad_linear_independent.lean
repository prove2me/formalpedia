-- Prove2me | Theorems.hex_76.hex_19.Thm_NewmanPenrose_real_tetrad_linear_independent
-- name    : NewmanPenrose.real_tetrad_linear_independent
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T12:49:50.656474+00:00
-- url     : https://prove2.me/theorems/761991be-6f79-4fdb-9d34-0a111c5118f0
-- title:
--   The real tetrad ℓ, n, x, y is linearly independent over C
-- statement:
--   The real tetrad {ell, n, x, y} is linearly independent over C: if a complex linear combination a*ell + b*n + c*x + d*y vanishes pointwise (all four components), then a = b = c = d = 0.  Route: pair the vanishing combination with n, ell, x, y in turn; the normalization and Gram tables read off -a, -b, c/2, d/2 respectively.
-- source:
--   Wikipedia, Newman–Penrose formalism, https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('In the case of the NP formalism, the vector basis chosen is a null tetrad: a set of four null vectors—two real, and a complex-conjugate pair.')

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose

namespace NewmanPenrose

/-! The real tetrad {ℓ, n, x, y} is linearly independent over ℂ: a complex
linear combination that vanishes pointwise has all coefficients zero.  Route:
pair the vanishing combination with n, ℓ, x, y using `minkC` bilinearity and
the normalization/Gram tables. -/

theorem real_tetrad_linear_independent (T : NewmanPenrose.NullTetrad)
    (a b c d : ℂ)
    (h : ∀ i, a * T.l i + b * T.n i + c * NewmanPenrose.xVec T i
      + d * NewmanPenrose.yVec T i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  sorry

end NewmanPenrose
