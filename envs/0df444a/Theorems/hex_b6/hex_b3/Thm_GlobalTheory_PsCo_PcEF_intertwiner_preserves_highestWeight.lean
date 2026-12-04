-- Prove2me | Theorems.hex_b6.hex_b3.Thm_GlobalTheory_PsCo_PcEF_intertwiner_preserves_highestWeight
-- name    : GlobalTheory.PsCo.PcEF.intertwiner_preserves_highestWeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:02:48.302685+00:00
-- url     : https://prove2.me/theorems/b6b3cc21-1764-5aea-a074-67dd0ed1b3a6
-- title:
--   Pc EF: intertwiner preserves highest Weight
-- statement:
--   The Pc EF construction uses the intertwiner preserves highest Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerPreservesHighestWeight.lean#L18-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerPreservesHighestWeight.lean#L18-L98

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_a4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerPreservesHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory.PsCo.Pc1 (Mat)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG

theorem GlobalTheory.PsCo.PcEF.intertwiner_preserves_highestWeight : HWVec := by sorry
