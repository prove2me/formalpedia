-- Prove2me | Theorems.hex_4a.hex_b6.Thm_Casey2026_lemma4
-- name    : Casey2026.lemma4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:51:05.584806+00:00
-- url     : https://prove2.me/theorems/4ab6a97e-ef56-57ca-9ddf-31541fc92df7
-- title:
--   Lemma 4: BPI via payment systems equals BPI
-- statement:
--   A committee satisfies Definition 5 (some supporting payment system has $\delta_c<n/k$ for all $c\notin W$) if and only if it satisfies BPI ($\sum_{i\in N_c}1/(s_i+1)<n/k$ for all $c\notin W$).
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 4

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma4 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) (W : Finset C) : BPIPay E W ↔ BPI E W := by sorry

end Casey2026
