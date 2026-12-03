-- Prove2me | Theorems.hex_6f.hex_30.Thm_Formalism_L2_Col_RowPar_lamVQ_int
-- name    : Formalism.L2.Col.RowPar.lamVQ_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:27.92316+00:00
-- url     : https://prove2.me/theorems/6f3089f2-8b41-5a5a-b807-895c96fe297b
-- title:
--   Row Par: lam VQ int
-- statement:
--   The Row Par construction uses the lam VQ int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L392-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L392-L404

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
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)

theorem Formalism.L2.Col.RowPar.lamVQ_int {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (i : Fin R.nV) : ∃ z : ℤ, (of P).lamVQ j i = z := by sorry
