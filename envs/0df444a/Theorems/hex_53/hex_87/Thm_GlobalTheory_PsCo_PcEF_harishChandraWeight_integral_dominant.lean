-- Prove2me | Theorems.hex_53.hex_87.Thm_GlobalTheory_PsCo_PcEF_harishChandraWeight_integral_dominant
-- name    : GlobalTheory.PsCo.PcEF.harishChandraWeight_integral_dominant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:05:47.310401+00:00
-- url     : https://prove2.me/theorems/538786aa-67c7-59f7-aa38-51aa585f546b
-- title:
--   Pc EF: harish Chandra Weight integral dominant
-- statement:
--   The Pc EF construction uses the harish Chandra Weight integral dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L73-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraWeightIntegralDominant.lean#L73-L106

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
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF

theorem GlobalTheory.PsCo.PcEF.harishChandraWeight_integral_dominant : GaInt := by sorry
