-- Prove2me | Theorems.hex_68.hex_71.Thm_GlobalTheory_PsCo_PcEF_fockCoordinates_span_finiteDimensional
-- name    : GlobalTheory.PsCo.PcEF.fockCoordinates_span_finiteDimensional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:53:10.350647+00:00
-- url     : https://prove2.me/theorems/6871b5e2-f60a-541a-9274-ad52b552907f
-- title:
--   Pc EF: fock Coordinates span finite Dimensional
-- statement:
--   The Pc EF construction uses the fock Coordinates span finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoordinatesSpanFiniteDimensional.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoordinatesSpanFiniteDimensional.lean#L14-L38

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_d4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoordinatesSpanFiniteDimensional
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
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG

theorem GlobalTheory.PsCo.PcEF.fockCoordinates_span_finiteDimensional : CoordFD := by sorry
