-- Prove2me | Theorems.hex_9e.hex_61.Thm_SZ_quadPisot_mem_S_iff
-- name    : SZ.quadPisot_mem_S_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:52:24.922482+00:00
-- url     : https://prove2.me/theorems/9e61cc04-3c0c-4f0e-86ab-09bd854df435
-- title:
--   SZ: quad Pisot mem S iff
-- statement:
--   **Theorem B.**  Among the quadratic Pisot numbers, membership in `𝒮` characterises the
--   golden mean.
--
--   Source: https://github.com/rwst/Even-Integral/blob/b26ca4e4c4c36b4054e604456af86c2c924d742e/SZ/Classification.lean#L133-L138
-- source:
--   https://github.com/rwst/Even-Integral/blob/b26ca4e4c4c36b4054e604456af86c2c924d742e/SZ/Classification.lean#L133-L138

import Definitions.hex_19.hex_81.Def_SZ_Silver
import Definitions.hex_9e.hex_07.Def_SZ_Tijdeman
import Definitions.hex_93.hex_ca.Def_SZ_QuadThm6
import Definitions.hex_5a.hex_cf.Def_SZ_GoldenS
import Mathlib.Tactic.LinearCombination
import Definitions.hex_73.hex_9b.Def_SZ_Classification
set_option autoImplicit false
open SZ
open Real

theorem SZ.quadPisot_mem_S_iff {α : ℝ} (h : IsQuadPisot α) : α ∈ S ↔ α = golden := by sorry
