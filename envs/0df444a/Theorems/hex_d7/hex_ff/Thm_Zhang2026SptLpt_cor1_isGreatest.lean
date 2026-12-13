-- Prove2me | Theorems.hex_d7.hex_ff.Thm_Zhang2026SptLpt_cor1_isGreatest
-- name    : Zhang2026SptLpt.cor1_isGreatest
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:38.122051+00:00
-- url     : https://prove2.me/theorems/d7ff3be8-7b96-59e8-89c5-b0829572259f
-- title:
--   Corollary 1: sup over v >= 1 of PoA_Cmax(v) is sqrt 2, attained
-- statement:
--   sqrt 2 is the greatest value of poaTwo on v >= 1.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 4, Corollary 1

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem cor1_isGreatest : IsGreatest (poaTwo '' Set.Ici 1) (Real.sqrt 2) := by
  sorry

end Zhang2026SptLpt
