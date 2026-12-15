-- Prove2me | Theorems.hex_d9.hex_52.Thm_JezernikReineke2026_remark_3_5_density
-- name    : JezernikReineke2026.remark_3_5_density
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:56.227668+00:00
-- url     : https://prove2.me/theorems/d9527eec-959a-5684-bc41-c347990d6850
-- title:
--   Remark 3.5: the complement of A has density 0
-- statement:
--   For k >= 2, the proportion of d in [1, N] with {eps_opt d} < 1/sqrt d tends to 0 as N tends to infinity.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, Remark 3.5 and its footnote

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem remark_3_5_density (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun d : ℕ =>
          Int.fract (epsOpt k * d) < 1 / Real.sqrt d)).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  sorry

end JezernikReineke2026
