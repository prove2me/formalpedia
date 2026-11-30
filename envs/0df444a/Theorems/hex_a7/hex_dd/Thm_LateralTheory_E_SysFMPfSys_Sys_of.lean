-- Prove2me | Theorems.hex_a7.hex_dd.Thm_LateralTheory_E_SysFMPfSys_Sys_of
-- name    : LateralTheory.E.SysFMPfSys.Sys_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:08.357564+00:00
-- url     : https://prove2.me/theorems/a7dd983e-a00e-5260-a775-1f3132ca3e88
-- title:
--   Sys FMPf Sys: Sys of
-- statement:
--   The Sys FMPf Sys construction uses the Sys of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean#L23-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean#L23-L75

import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Theorems.hex_ce.hex_73.Thm_LateralTheory_E_SysPf_Sys_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.SysFMPfAlg
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfSys

theorem LateralTheory.E.SysFMPfSys.Sys_of (hI : IdemSec) : Sys := by sorry
