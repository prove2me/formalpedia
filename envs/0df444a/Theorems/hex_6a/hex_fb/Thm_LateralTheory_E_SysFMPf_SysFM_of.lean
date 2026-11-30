-- Prove2me | Theorems.hex_6a.hex_fb.Thm_LateralTheory_E_SysFMPf_SysFM_of
-- name    : LateralTheory.E.SysFMPf.SysFM_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:07:43.029416+00:00
-- url     : https://prove2.me/theorems/6afb56f2-0d6b-5a01-9569-0d78c6c7eafa
-- title:
--   Sys FMPf: Sys FM of
-- statement:
--   The Sys FMPf construction uses the Sys FM of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPf.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPf.lean#L40-L46

import Definitions.hex_c2.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_NbIsoPf
import Definitions.hex_9d.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPf

theorem LateralTheory.E.SysFMPf.SysFM_of (hS : Sys) (hE : FMex) (hR : FMrange) : LateralTheory.E.NbIsoPf.SysFM := by sorry
