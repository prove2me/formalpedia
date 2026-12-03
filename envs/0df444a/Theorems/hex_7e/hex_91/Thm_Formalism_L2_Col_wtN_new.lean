-- Prove2me | Theorems.hex_7e.hex_91.Thm_Formalism_L2_Col_wtN_new
-- name    : Formalism.L2.Col.wtN_new
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:29.481987+00:00
-- url     : https://prove2.me/theorems/7e9191ce-d1bc-55f8-9b0c-2c3eb0c13868
-- title:
--   Col: wt N new
-- statement:
--   The Col construction uses the wt N new property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L456-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L456-L466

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

theorem Formalism.L2.Col.wtN_new {R : Ranks} (P : HCParam R) {j : ℕ} (hj : j < R.m) {n : ℕ} (h1 : R.N j ≤ n) (h2 : n < R.N (j + 1)) :
    Examples₂.wtN P n = -wG R (P.e ⟨j, hj⟩) (j + 1) := by sorry
