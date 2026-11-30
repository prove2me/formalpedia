-- Prove2me | Theorems.hex_d5.hex_4e.Thm_Formalism_MainNotions_product_zeroth_first_parts_logb_add_one_nonneg
-- name    : Formalism.MainNotions.product_zeroth_first_parts.logb_add_one_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:16.601204+00:00
-- url     : https://prove2.me/theorems/d54e40e9-4290-535c-a83e-1e03553267ae
-- title:
--   product zeroth first parts: logb add one nonneg
-- statement:
--   The product zeroth first parts construction uses the logb add one nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LogbAddOneNonneg.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LogbAddOneNonneg.lean#L14-L17

import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts

theorem Formalism.MainNotions.product_zeroth_first_parts.logb_add_one_nonneg {l : ℕ} (hl : 1 < l) {a : ℝ} (ha : (l : ℝ) ≤ a) : 0 ≤ Real.logb l a + 1 := by sorry
