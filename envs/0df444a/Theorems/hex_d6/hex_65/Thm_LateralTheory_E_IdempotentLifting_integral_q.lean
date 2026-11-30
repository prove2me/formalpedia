-- Prove2me | Theorems.hex_d6.hex_65.Thm_LateralTheory_E_IdempotentLifting_integral_q
-- name    : LateralTheory.E.IdempotentLifting.integral_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:25.824775+00:00
-- url     : https://prove2.me/theorems/d6659057-74e9-5eb6-94fd-e6595d27e5d9
-- title:
--   Idempotent Lifting: integral q
-- statement:
--   The Idempotent Lifting construction uses the integral q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemLiftOf.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemLiftOf.lean#L14-L16

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_89.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_IdemLiftOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.IdempotentLifting

theorem LateralTheory.E.IdempotentLifting.integral_q : (algebraMap ℤ Aq).IsIntegral := by sorry
