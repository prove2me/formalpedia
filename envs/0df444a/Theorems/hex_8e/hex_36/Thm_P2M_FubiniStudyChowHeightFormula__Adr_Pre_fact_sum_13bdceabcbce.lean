-- Prove2me | Theorems.hex_8e.hex_36.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_sum_13bdceabcbce
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_sum_13bdceabcbce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:04:06.684585+00:00
-- url     : https://prove2.me/theorems/8e364484-a51a-50a1-b637-b14df806fbfc
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre fact sum 13bdceabcbce: P2 M Fubini Study Chow Height Formula  Adr Pre fact sum 13bdceabcbce
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre fact sum 13bdceabcbce construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre fact sum 13bdceabcbce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L50-L58

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open FubiniStudyChowHeightFormula₂.Adr.Pre
open GlobalTheory.PDA.Model TensorProduct
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_sum_13bdceabcbce {D : Type} [CommRing D] (x y : D) (w w' : ℕ → D) (hw : ∀ k, (k.factorial : D) * w k = x ^ k)
    (hw' : ∀ k, (k.factorial : D) * w' k = y ^ k) (m : ℕ) :
    (m.factorial : D) * ∑ k ∈ Finset.HasAntidiagonal.antidiagonal m, w k.1 * w' k.2 = (x + y) ^ m := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«fact_sum» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_sum_13bdceabcbce
