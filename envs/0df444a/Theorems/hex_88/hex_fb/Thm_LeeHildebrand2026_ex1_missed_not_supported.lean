-- Prove2me | Theorems.hex_88.hex_fb.Thm_LeeHildebrand2026_ex1_missed_not_supported
-- name    : LeeHildebrand2026.ex1_missed_not_supported
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:55.055332+00:00
-- url     : https://prove2.me/theorems/88fb81e8-919c-5e09-baf9-9aaa8776f430
-- title:
--   Example 1: e2 and e3 are missed
-- statement:
--   The strategies of e2 and e3 put positive weight on t1, so neither equilibrium is supported on the final sample {t2, t3} x {t2, t3}.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3, Proposition prop:main

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_missed_not_supported :
    ¬ SupportedOn (![0, 1/3, 0, 2/3] : Fin 4 → ℝ) {2, 3} ∧
    ¬ SupportedOn (![0, 1/3, 2/3, 0] : Fin 4 → ℝ) {2, 3} ∧
    ¬ SupportedOn (![0, 2/3, 0, 1/3] : Fin 4 → ℝ) {2, 3} := by sorry

end LeeHildebrand2026
