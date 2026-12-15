-- Prove2me | Theorems.hex_55.hex_36.Thm_ElliottHalberstam_stdAddChar_eq_eC
-- name    : ElliottHalberstam.stdAddChar_eq_eC
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:53.781485+00:00
-- url     : https://prove2.me/theorems/55368c6b-e76f-5993-998b-611e546dbc82
-- title:
--   Standard additive character of Z/qZ as e(x)
-- statement:
--   For $b\in\mathbb N$ and $m\in\mathbb Z$, the standard additive character of $\mathbb Z/q\mathbb Z$ evaluated at $-bm$ equals $$e\!\left(m\cdot\frac{-b}{q}\right),\qquad e(x)=\exp(2\pi i x).$$
--
--   **Role.** Classical large sieve material from the ErdosMath repository's ElliottHalberstam formalisation, used here by the hybrid large sieve in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L253-L259

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Mathlib

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.stdAddChar_eq_eC (b : ℕ) (m : ℤ) :
    ZMod.stdAddChar (-((b : ZMod q) * (m : ZMod q))) = eC ((m : ℝ) * (-(b : ℝ) / q)) := by sorry
