-- Prove2me | Theorems.hex_5e.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_need3_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_need3_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:25:00.895141+00:00
-- url     : https://prove2.me/theorems/5e8bba28-115a-5ad9-b5e8-e6399f1a9c58
-- title:
--   Pf: nc need3 of
-- statement:
--   The Pf construction uses the nc need3 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeNeedPrice.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeNeedPrice.lean#L28-L30

import Definitions.hex_14.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalFamilyOfThreshold
import Definitions.hex_d4.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeNeedPrice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_need3_of (C₀ : ℝ) (hS : nd_NeedSize) (hP : PriceBound C₀) : nc_Need3 C₀ := by sorry
