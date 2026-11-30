-- Prove2me | Theorems.hex_7c.hex_e6.Thm_LateralTheory_E_LevelsGenPf_tensCop
-- name    : LateralTheory.E.LevelsGenPf.tensCop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:23.381429+00:00
-- url     : https://prove2.me/theorems/7ce67e56-cc04-5863-abc1-53046b618b2a
-- title:
--   Levels Gen Pf: tens Cop
-- statement:
--   The Levels Gen Pf construction uses the tens Cop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpectrumLimits/TensCop.lean#L11-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpectrumLimits/TensCop.lean#L11-L67

import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
import Mathlib.RingTheory.PiTensorProduct
import Definitions.hex_14.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits_TensCop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelsGenPf
open LateralTheory.E.CechLevelsPf LateralTheory.E.LevelsPf
open PiTensorProduct

theorem LateralTheory.E.LevelsGenPf.tensCop : TensCop := by sorry
