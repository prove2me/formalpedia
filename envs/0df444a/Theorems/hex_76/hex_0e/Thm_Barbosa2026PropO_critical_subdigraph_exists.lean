-- Prove2me | Theorems.hex_76.hex_0e.Thm_Barbosa2026PropO_critical_subdigraph_exists
-- name    : Barbosa2026PropO.critical_subdigraph_exists
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:02:45.131064+00:00
-- url     : https://prove2.me/theorems/760e0f2e-2888-5888-8cfb-74b7c4337517
-- title:
--   Every k-digraph with Property O contains a critical subdigraph
-- statement:
--   Any k-digraph with Property O has a critical subdigraph (V', E') with V' ⊆ V and E' ⊆ E.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Section 2

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem critical_subdigraph_exists {α : Type*} [DecidableEq α] (k : ℕ) (V : Finset α)
    (E : Finset (Fin k → α)) (hK : IsKDigraph k V E) (hO : PropO V E) :
    ∃ V' ⊆ V, ∃ E' ⊆ E, IsCritical k V' E' := by
  sorry

end Barbosa2026PropO
