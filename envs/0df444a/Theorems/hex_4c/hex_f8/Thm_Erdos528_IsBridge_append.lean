-- Prove2me | Theorems.hex_4c.hex_f8.Thm_Erdos528_IsBridge_append
-- name    : Erdos528.IsBridge.append
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:49.731604+00:00
-- url     : https://prove2.me/theorems/4cf86990-957f-5668-a73a-a2a121400398
-- title:
--   Concatenating two bridges gives a bridge
-- statement:
--   Concatenating two bridges gives a bridge.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L358-L403

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.IsBridge.append {i : Fin k} {m n : ℕ} {t : Fin m → Step k} {u : Fin n → Step k}
    (ht : IsBridge i t) (hu : IsBridge i u) : IsBridge i (Fin.append t u) := by sorry
