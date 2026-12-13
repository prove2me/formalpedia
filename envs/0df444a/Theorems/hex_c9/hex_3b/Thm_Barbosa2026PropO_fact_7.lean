-- Prove2me | Theorems.hex_c9.hex_3b.Thm_Barbosa2026PropO_fact_7
-- name    : Barbosa2026PropO.fact_7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:18.46605+00:00
-- url     : https://prove2.me/theorems/c93b8cb9-e6d7-5da0-8f6c-cee88e79cebf
-- title:
--   Fact 7: a blocking order rules out Property O (k ≥ 3)
-- statement:
--   If k ≥ 3, every diedge lies in V and r is a blocking order, then (V, E) does not have Property O.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Fact 7

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem fact_7 {α : Type*} {k : ℕ} (hk : 0 < k) (hk3 : 3 ≤ k) (V : Finset α)
    (E : Finset (Fin k → α)) (hV : ∀ e ∈ E, ∀ i, e i ∈ V) (r : α → ℕ)
    (hb : IsBlocking hk V E r) : ¬ PropO V E := by
  sorry

end Barbosa2026PropO
