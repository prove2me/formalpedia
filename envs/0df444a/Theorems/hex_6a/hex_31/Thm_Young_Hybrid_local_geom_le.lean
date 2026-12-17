-- Prove2me | Theorems.hex_6a.hex_31.Thm_Young_Hybrid_local_geom_le
-- name    : Young.Hybrid.local_geom_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:15.8316+00:00
-- url     : https://prove2.me/theorems/6a3178c9-42d5-5846-8c44-806738095112
-- title:
--   The local factor
-- statement:
--   The local factor: $Σ_{e < n} p^{-e\varepsilon } \le  c_p \cdot  (p^v)^\varepsilon $ for $v \ge  1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Multiplicity`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean#L62-L95

import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.local_geom_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : 1 ≤ v) (n : ℕ) :
    ∑ e ∈ range n, ((p : ℝ) ^ (-ε)) ^ e ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else 1 / (1 - (2 : ℝ) ^ (-ε))) *
        ((p : ℝ) ^ v) ^ ε := by sorry
