-- Prove2me | Theorems.hex_8f.hex_3c.Thm_Eden_periodicGlobalGrowthDimension_eq_three
-- name    : Eden.periodicGlobalGrowthDimension_eq_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:05:26.610412+00:00
-- url     : https://prove2.me/theorems/8f3c5c43-6b9b-5ea0-9d81-4ecc48c12e08
-- title:
--   Eden: periodic Global Growth Dimension eq three
-- statement:
--   The dimension formed from periodic-set spatial suprema before time limits equals
--   three.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/PeriodicGlobalDimension.lean#L84-L86
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/PeriodicGlobalDimension.lean#L84-L86

import Definitions.hex_fd.hex_e2.Def_Eden_PeriodicGlobalGrowth
import Definitions.hex_fc.hex_7b.Def_Eden_PeriodicGlobalDimension
set_option autoImplicit true
noncomputable section
open Set
open Eden

theorem Eden.periodicGlobalGrowthDimension_eq_three {c : ℝ} (hc : 4 < c) :
    periodicGlobalGrowthDimension c = 3 := by sorry
