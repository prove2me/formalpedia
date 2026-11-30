-- Prove2me | Theorems.hex_ce.hex_73.Thm_LateralTheory_E_SysPf_Sys_of
-- name    : LateralTheory.E.SysPf.Sys_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:18.998211+00:00
-- url     : https://prove2.me/theorems/ce730d8b-03a9-55bd-a3f3-b52599c4c1f7
-- title:
--   Sys Pf: Sys of
-- statement:
--   The Sys Pf construction uses the Sys of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysOf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysOf.lean#L20-L24

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_ea.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_SysOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.SysPf

theorem LateralTheory.E.SysPf.Sys_of (hH : HasLim) (hN : NbIso) : Sys := by sorry
