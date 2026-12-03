-- Prove2me | Theorems.hex_50.hex_1b.Thm_Formalism_L2_Col_RowPar_sgTrue_eq
-- name    : Formalism.L2.Col.RowPar.sgTrue_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:58.484618+00:00
-- url     : https://prove2.me/theorems/501bd49a-ea78-5838-9de2-2a9c832f0f84
-- title:
--   Row Par: sg True eq
-- statement:
--   The Row Par construction uses the sg True eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L575-L581
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L575-L581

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

theorem Formalism.L2.Col.RowPar.sgTrue_eq (i : Fin (R.N R.m - 1)) :
    (((of P).sgTrue).w i : ℚ) = ((of P).sgHC i.1 - sh R) - rhoVec (R.N R.m - 1) i := by sorry
