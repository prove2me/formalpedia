-- Prove2me | Theorems.hex_79.hex_b5.Thm_Formalism_L2_Col_ChainCounts_intAt_zpow_mul
-- name    : Formalism.L2.Col.ChainCounts.intAt_zpow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:18.941641+00:00
-- url     : https://prove2.me/theorems/79b51bd0-45b0-54a1-ba6f-5a77537e9f2f
-- title:
--   Chain Counts: int At zpow mul
-- statement:
--   The Chain Counts construction uses the int At zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L44-L50

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.ChainCounts.intAt_zpow_mul (P : HeightOneSpectrum (𝓞 E)) {k : ℤ} (hk : 0 ≤ k) {a : E} (ha : IntAt P a) :
    IntAt P ((qOf P : E) ^ k * a) := by sorry
