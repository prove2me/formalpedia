-- Prove2me | Theorems.hex_52.hex_f8.Thm_PositivityTheory_RgGu_NR_compact
-- name    : PositivityTheory.RgGu.NR.compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:57:11.307589+00:00
-- url     : https://prove2.me/theorems/52f83243-65ae-4ef0-91ab-1707476969c9
-- title:
--   NR: compact
-- statement:
--   The NR construction uses the compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/Compact.lean#L292-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/Compact.lean#L292-L306

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_39.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Compact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.Compact

theorem PositivityTheory.RgGu.NR.compact (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    Compact k := by sorry
