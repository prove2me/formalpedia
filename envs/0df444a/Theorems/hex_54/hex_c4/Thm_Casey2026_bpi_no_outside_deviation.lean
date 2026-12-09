-- Prove2me | Theorems.hex_54.hex_c4.Thm_Casey2026_bpi_no_outside_deviation
-- name    : Casey2026.bpi_no_outside_deviation
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:52:07.705864+00:00
-- url     : https://prove2.me/theorems/54c4db77-c3e0-541d-aadd-7280102ca7a2
-- title:
--   BPI excludes core deviations to outside candidates
-- statement:
--   If $W$ satisfies BPI, then no core-deviating group $(S,T)$ has $T\cap W=\emptyset$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Section 2.2, paragraph after Lemma 7

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem bpi_no_outside_deviation {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} (h : BPI E W)
    {S : Finset V} {T : Finset C} (hTW : Disjoint T W) : ¬ IsCoreDeviating E W S T := by sorry

end Casey2026
