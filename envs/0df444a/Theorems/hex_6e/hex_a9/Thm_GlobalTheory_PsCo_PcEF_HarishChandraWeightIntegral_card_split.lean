-- Prove2me | Theorems.hex_6e.hex_a9.Thm_GlobalTheory_PsCo_PcEF_HarishChandraWeightIntegral_card_split
-- name    : GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral.card_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:23.521487+00:00
-- url     : https://prove2.me/theorems/6ea97d1a-70f3-5f8f-bf6f-f66eee4cac56
-- title:
--   Harish Chandra Weight Integral: card split
-- statement:
--   The Harish Chandra Weight Integral construction uses the card split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L16-L41

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_31.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraWeightIntegralDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.HarishChandraWeightIntegral.card_split (ε : Fin n → Bool) (a : Fin n) :
    (univ.filter fun b => a < b ∧ ε b = ε a).card + (univ.filter fun b => b < a ∧ ε b = ε a).card + 1 =
      (univ.filter fun b => ε b = ε a).card := by sorry
