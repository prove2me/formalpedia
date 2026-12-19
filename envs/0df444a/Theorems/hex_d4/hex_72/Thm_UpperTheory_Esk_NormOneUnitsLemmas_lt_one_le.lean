-- Prove2me | Theorems.hex_d4.hex_72.Thm_UpperTheory_Esk_NormOneUnitsLemmas_lt_one_le
-- name    : UpperTheory.Esk.NormOneUnitsLemmas.lt_one_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:55:29.727487+00:00
-- url     : https://prove2.me/theorems/d4728582-dc63-5b66-8fbf-e5efa743f20c
-- title:
--   Norm One Units Lemmas: lt one le
-- statement:
--   The Norm One Units Lemmas construction uses the lt one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfGUnit.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfGUnit.lean#L39-L45

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_e5.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfGUnit
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Sd.Wc
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.NormOneUnitsLemmas

theorem UpperTheory.Esk.NormOneUnitsLemmas.lt_one_le (a : WithZero (Multiplicative ℤ)) (h : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by sorry
