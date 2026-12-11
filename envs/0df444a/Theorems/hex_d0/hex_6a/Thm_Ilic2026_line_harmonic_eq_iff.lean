-- Prove2me | Theorems.hex_d0.hex_6a.Thm_Ilic2026_line_harmonic_eq_iff
-- name    : Ilic2026.line_harmonic_eq_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:00:29.190974+00:00
-- url     : https://prove2.me/theorems/d06a5dcf-51e4-57a2-b361-d1ea27b303a1
-- title:
--   Theorem 1.4: $H(L(G))=n/2$ iff $G$ is 2-regular
-- statement:
--   If every vertex of $G$ has degree at least 2, then $H(L(G))=|V(G)|/2$ if and only if every vertex has degree exactly 2 (every component is a cycle).
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Theorem 1.4, equality part

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem line_harmonic_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, 2 ≤ G.degree v) :
    harmonic G.lineGraph = (Fintype.card V : ℝ) / 2 ↔ ∀ v, G.degree v = 2 := by sorry

end Ilic2026
