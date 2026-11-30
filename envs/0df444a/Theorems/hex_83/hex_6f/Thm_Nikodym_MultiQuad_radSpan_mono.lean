-- Prove2me | Theorems.hex_83.hex_6f.Thm_Nikodym_MultiQuad_radSpan_mono
-- name    : Nikodym.MultiQuad.radSpan_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:51.829774+00:00
-- url     : https://prove2.me/theorems/836f03a6-107e-524f-bb46-ed70bd821720
-- title:
--   Multi Quad: rad Span mono
-- statement:
--   Blueprint K01 (auxiliary).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L90-L91
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L90-L91

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.radSpan_mono {s t : Finset ℕ} (hts : t ⊆ s) : radSpan t ≤ radSpan s := by sorry
