-- Prove2me | Theorems.hex_8b.hex_90.Thm_ElliottHalberstam_norm_vmLog_le
-- name    : ElliottHalberstam.norm_vmLog_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:05:59.839786+00:00
-- url     : https://prove2.me/theorems/8b902ff9-0df9-556a-85fc-58dab50cb368
-- title:
--   A trivial bound for χΛ(log)^k
-- statement:
--   For $k \in \mathbb{N}$, a Dirichlet character $\chi$ and $n \ge 1$,
--   $$|\chi(n)\Lambda(n)(\log n)^k| \le (\log n)^{k+1}.$$
--
--   _Role:_ the pointwise bound needed when removing the smoothing.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/UnsmoothedSums.lean#L95-L106

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.norm_vmLog_le (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmLog k χ n‖ ≤ Real.log n ^ (k + 1) := by sorry
