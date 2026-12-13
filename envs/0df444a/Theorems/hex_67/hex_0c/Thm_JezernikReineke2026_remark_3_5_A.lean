-- Prove2me | Theorems.hex_67.hex_0c.Thm_JezernikReineke2026_remark_3_5_A
-- name    : JezernikReineke2026.remark_3_5_A
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:34.653077+00:00
-- url     : https://prove2.me/theorems/670c6795-1f07-5e22-bd4f-2c65f46c4d22
-- title:
--   Remark 3.5: d in A gives d {eps d} >= sqrt d
-- statement:
--   If d >= 1 and {eps_opt d} >= 1/sqrt d, then d {eps_opt d} >= sqrt d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, Remark 3.5

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem remark_3_5_A (k : ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hA : 1 / Real.sqrt d ≤ Int.fract (epsOpt k * d)) :
    Real.sqrt d ≤ (d : ℝ) * Int.fract (epsOpt k * d) := by
  sorry

end JezernikReineke2026
