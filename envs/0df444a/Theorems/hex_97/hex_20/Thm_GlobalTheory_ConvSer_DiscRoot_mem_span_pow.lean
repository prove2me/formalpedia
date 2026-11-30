-- Prove2me | Theorems.hex_97.hex_20.Thm_GlobalTheory_ConvSer_DiscRoot_mem_span_pow
-- name    : GlobalTheory.ConvSer.DiscRoot.mem_span_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:12:35.167274+00:00
-- url     : https://prove2.me/theorems/97206b02-ed3f-41aa-ad7f-f68e91dc8221
-- title:
--   Disc Root: mem span pow
-- statement:
--   The Disc Root construction uses the mem span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRootOpenDiscOfWeierstrassDegree.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRootOpenDiscOfWeierstrassDegree.lean#L21-L38

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRootOpenDiscOfWeierstrassDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.DiscRoot
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.ConvSer.DiscRoot.mem_span_pow (p x : ball K) (n : ℕ) :
    x ∈ Ideal.span {p} ^ n ↔ ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by sorry
