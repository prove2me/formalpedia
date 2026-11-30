-- Prove2me | Theorems.hex_85.hex_9d.Thm_Kyprianou_Ch08_tauPlus_congr
-- name    : Kyprianou.Ch08.tauPlus_congr
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T15:16:57.624818+00:00
-- url     : https://prove2.me/theorems/859de6bd-1c7d-5646-a55c-d50a6dd7807e
-- title:
--   Exit-time extensionality: pointwise path agreement gives pointwise exit-time agreement
-- statement:
--   Let $X, X' : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ be two paths, let $a \in \mathbb{R}$ and fix $\omega \in \Omega$. If the two paths agree at every time for this $\omega$, i.e. $X(u,\omega) = X'(u,\omega)$ for all $u \ge 0$, then their upward exit times at level $a$ agree:
--   $$\tau^+_X(a,\omega) = \tau^+_{X'}(a,\omega).$$
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; non-source technical child required for Kyprianou Chapter 8

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.tauPlus_congr
    {Ω : Type*} {X X' : ℝ≥0 → Ω → ℝ} {a : ℝ} {ω : Ω}
    (h : ∀ u, X u ω = X' u ω) :
    Kyprianou.Ch08.tauPlus X a ω = Kyprianou.Ch08.tauPlus X' a ω := by
  sorry
