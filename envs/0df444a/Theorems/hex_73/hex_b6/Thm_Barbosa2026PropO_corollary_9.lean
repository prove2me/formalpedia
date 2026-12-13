-- Prove2me | Theorems.hex_73.hex_b6.Thm_Barbosa2026PropO_corollary_9
-- name    : Barbosa2026PropO.corollary_9
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:50.780497+00:00
-- url     : https://prove2.me/theorems/73b6a0de-5dcb-5482-805c-74604f51fa38
-- title:
--   Corollary 9: critical digraphs have |E| ≥ |V|
-- statement:
--   Every critical k-digraph (k ≥ 1) has at least as many diedges as vertices.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Corollary 9

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem corollary_9 {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k) (V : Finset α)
    (E : Finset (Fin k → α)) (hc : IsCritical k V E) : V.card ≤ E.card := by
  sorry

end Barbosa2026PropO
