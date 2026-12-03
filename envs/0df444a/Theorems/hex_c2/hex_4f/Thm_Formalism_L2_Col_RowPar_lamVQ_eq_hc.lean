-- Prove2me | Theorems.hex_c2.hex_4f.Thm_Formalism_L2_Col_RowPar_lamVQ_eq_hc
-- name    : Formalism.L2.Col.RowPar.lamVQ_eq_hc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:58.376359+00:00
-- url     : https://prove2.me/theorems/c24f0523-020a-5ac4-8f82-ad62c6b8a8b7
-- title:
--   Row Par: lam VQ eq hc
-- statement:
--   The Row Par construction uses the lam VQ eq hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L313-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L313-L330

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

theorem Formalism.L2.Col.RowPar.lamVQ_eq_hc (S : RowPar R) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (i : Fin R.nV) :
    S.lamVQ j i = (S.hcV j i.1 - 1 / 2) - rhoVec R.nV i := by sorry
