-- Prove2me | Theorems.hex_75.hex_ba.Thm_NewmanPenrose_minkowski_form_in_tetrad_components
-- name    : NewmanPenrose.minkowski_form_in_tetrad_components
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T12:55:34.747862+00:00
-- url     : https://prove2.me/theorems/75ba7d16-b466-5de0-9184-f07924bd2ac5
-- title:
--   The Lorentzian form in real-tetrad components: -2ab + (c^2 + d^2)/2
-- statement:
--   The line element in real-tetrad components: for a vector v expanded as v = a*ell + b*n + c*x + d*y (x = Re m, y = Im m), the Lorentzian form takes the value -2ab + (c^2 + d^2)/2.  This exhibits the Lorentzian signature (-,+,+,+) explicitly in the real frame of the null tetrad - the source's 'Lorentzian-signature metric' read in tetrad components.
-- source:
--   Wikipedia, Newman–Penrose formalism, https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism (source of the quoted statements, reproduced verbatim in the definition file) (the adopted convention {(−,+,+,+); ℓn=−1, mm̄=1}; 'The formalism is developed for four-dimensional spacetime, with a Lorentzian-signature metric.')

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose

namespace NewmanPenrose

/-! The line element in real-tetrad components: for a vector expanded as
v = a ℓ + b n + c x + d y (x = Re m, y = Im m), the Lorentzian form takes the
value −2ab + (c² + d²)/2 — the source's Lorentzian-signature metric read in
the null tetrad's real frame. -/

theorem minkowski_form_in_tetrad_components (T : NewmanPenrose.NullTetrad)
    (v : NewmanPenrose.Sp) (a b c d : ℂ)
    (hv : ∀ i, v i = a * T.l i + b * T.n i + c * NewmanPenrose.xVec T i
      + d * NewmanPenrose.yVec T i) :
    NewmanPenrose.minkC v v = -2 * a * b + (c ^ 2 + d ^ 2) / 2 := by
  sorry

end NewmanPenrose
