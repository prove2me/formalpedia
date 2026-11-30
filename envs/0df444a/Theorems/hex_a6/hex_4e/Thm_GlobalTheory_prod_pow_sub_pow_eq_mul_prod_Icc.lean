-- Prove2me | Theorems.hex_a6.hex_4e.Thm_GlobalTheory_prod_pow_sub_pow_eq_mul_prod_Icc
-- name    : GlobalTheory.prod_pow_sub_pow_eq_mul_prod_Icc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:51:23.984934+00:00
-- url     : https://prove2.me/theorems/a64e724d-b207-5742-b430-6452b3d29e06
-- title:
--   Global Theory: prod pow sub pow eq mul prod Icc
-- statement:
--   The Global Theory construction uses the prod pow sub pow eq mul prod Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIndicesColumnRowLevelsExact.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIndicesColumnRowLevelsExact.lean#L9-L26

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.prod_pow_sub_pow_eq_mul_prod_Icc (g : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (g ^ k - g ^ j) =
      g ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 1 k, (g ^ j - 1) := by sorry
