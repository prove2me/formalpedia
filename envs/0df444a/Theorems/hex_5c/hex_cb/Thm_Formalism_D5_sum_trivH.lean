-- Prove2me | Theorems.hex_5c.hex_cb.Thm_Formalism_D5_sum_trivH
-- name    : Formalism.D5.sum_trivH
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:09:10.500798+00:00
-- url     : https://prove2.me/theorems/5ccbd069-5862-4418-a6c5-d3445ff363c4
-- title:
--   D5: sum triv H
-- statement:
--   The D5 construction uses the sum triv H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThickAverageLoss/ThickAverageProofs/ThickAverage.lean#L167-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThickAverageLoss/ThickAverageProofs/ThickAverage.lean#L167-L201

import Definitions.hex_14.hex_3a.Def_Formalism_ThickAverageLoss_ParametersAveragedDifferenceBound
import Definitions.hex_a3.hex_52.Def_Formalism_ThickAverageLoss_PartnersToFactorsAt
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.D5
open Formalism Formalism.CMTypeGaloisData Formalism.WT Formalism.WeightedSieveThreeParameter
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
open Classical

theorem Formalism.D5.sum_trivH (Hs : CycHost H) (F : AddChar (E0 × H) ℂ → ℂ) :
    ∑ ψ : AddChar (E0 × H) ℂ, (if TrivH ψ then ψ e10 * F ψ else 0)
      = F 0 + F Hs.psC - F Hs.chC - F Hs.chpsC := by sorry
