-- Prove2me | Theorems.hex_c0.hex_64.Thm_Formalism_L2_Col_int_gap
-- name    : Formalism.L2.Col.int_gap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:32.49491+00:00
-- url     : https://prove2.me/theorems/c0645846-86ec-5818-9410-443d0559245f
-- title:
--   Col: int gap
-- statement:
--   The Col construction uses the int gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L51-L56

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions

theorem Formalism.L2.Col.int_gap {a b : ℚ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) (h : a < b) : a + 1 ≤ b := by sorry
