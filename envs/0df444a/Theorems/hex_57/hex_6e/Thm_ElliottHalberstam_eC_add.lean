-- Prove2me | Theorems.hex_57.hex_6e.Thm_ElliottHalberstam_eC_add
-- name    : ElliottHalberstam.eC_add
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:53.255922+00:00
-- url     : https://prove2.me/theorems/576e9154-fa64-54af-91d7-ad9295d6f014
-- title:
--   Additivity of e(x)
-- statement:
--   For real $x,y$, the additive character $e(x)=\exp(2\pi i x)$ satisfies $$e(x+y)=e(x)\,e(y).$$
--
--   **Role.** Classical large sieve material from the ErdosMath repository's ElliottHalberstam formalisation, used here by the hybrid large sieve in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L35-L36

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Mathlib

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by sorry
