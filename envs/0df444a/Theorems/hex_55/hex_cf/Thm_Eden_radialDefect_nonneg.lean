-- Prove2me | Theorems.hex_55.hex_cf.Thm_Eden_radialDefect_nonneg
-- name    : Eden.radialDefect_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:20:47.149455+00:00
-- url     : https://prove2.me/theorems/55cf8e4c-d117-4bce-91c7-f3194229cfbf
-- title:
--   Eden: radial Defect nonneg
-- statement:
--   The Eden construction uses the radial Defect nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/VolumeGrowth.lean#L30-L31
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/VolumeGrowth.lean#L30-L31

import Definitions.hex_38.hex_fd.Def_Eden_FactorBounds
import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
set_option autoImplicit true
noncomputable section
open Set
open Eden

theorem Eden.radialDefect_nonneg {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : 0 ≤ radialDefect t s := by sorry
