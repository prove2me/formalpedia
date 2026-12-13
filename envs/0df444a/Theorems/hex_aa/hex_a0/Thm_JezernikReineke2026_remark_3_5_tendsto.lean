-- Prove2me | Theorems.hex_aa.hex_a0.Thm_JezernikReineke2026_remark_3_5_tendsto
-- name    : JezernikReineke2026.remark_3_5_tendsto
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:45.153398+00:00
-- url     : https://prove2.me/theorems/aaa0a83a-8d8f-5c5a-b96d-eb4b7a1e52dc
-- title:
--   Remark 3.5: the condition of Theorem 3.4 holds along A
-- statement:
--   If d_i tends to infinity and every d_i lies in A = {d >= 1 : {eps_opt d} >= 1/sqrt d}, then d_i {eps_opt d_i} tends to infinity.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, Remark 3.5

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem remark_3_5_tendsto (k : ℕ) (dseq : ℕ → ℕ) (hd : Filter.Tendsto dseq Filter.atTop Filter.atTop)
    (hA : ∀ i, 1 ≤ dseq i ∧ 1 / Real.sqrt (dseq i) ≤ Int.fract (epsOpt k * dseq i)) :
    Filter.Tendsto (fun i => (dseq i : ℝ) * Int.fract (epsOpt k * dseq i)) Filter.atTop Filter.atTop := by
  sorry

end JezernikReineke2026
