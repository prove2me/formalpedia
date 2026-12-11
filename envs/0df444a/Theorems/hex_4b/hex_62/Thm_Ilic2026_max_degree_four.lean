-- Prove2me | Theorems.hex_4b.hex_62.Thm_Ilic2026_max_degree_four
-- name    : Ilic2026.max_degree_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:03:49.829418+00:00
-- url     : https://prove2.me/theorems/4b623806-2c2b-5b6f-b121-a5a7812f9b01
-- title:
--   Remark 3.4(c): $\Delta\le4$ implies $R(G)>n/4$
-- statement:
--   Every connected graph of order $n\ge2$ with maximum degree at most 4 satisfies $R(G)>n/4$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Remark 3.4(c)

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem max_degree_four {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hn : 2 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 4) :
    (Fintype.card V : ℝ) / 4 < randic G := by sorry

end Ilic2026
