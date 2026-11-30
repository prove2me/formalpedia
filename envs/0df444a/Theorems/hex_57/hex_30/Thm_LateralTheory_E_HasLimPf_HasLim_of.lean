-- Prove2me | Theorems.hex_57.hex_30.Thm_LateralTheory_E_HasLimPf_HasLim_of
-- name    : LateralTheory.E.HasLimPf.HasLim_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:53.810403+00:00
-- url     : https://prove2.me/theorems/57302a0d-b686-58d5-908a-5c0dd6914ed2
-- title:
--   Has Lim Pf: Has Lim of
-- statement:
--   The Has Lim Pf construction uses the Has Lim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HasLimPf.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HasLimPf.lean#L25-L33

import Definitions.hex_ea.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_SysOf
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Definitions.hex_fb.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_HasLimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.HasLimPf

theorem LateralTheory.E.HasLimPf.HasLim_of (hL : Loc) : LateralTheory.E.SysPf.HasLim := by sorry
