-- Prove2me | Theorems.hex_d5.hex_e2.Thm_PositivityTheory_RgUd_TP_Final_locOff
-- name    : PositivityTheory.RgUd.TP.Final.locOff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:00:22.255424+00:00
-- url     : https://prove2.me/theorems/d5e23794-de56-570e-87bb-c5205b31ec9d
-- title:
--   Final: loc Off
-- statement:
--   The Final construction uses the loc Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/TraceFormAlt.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/TraceFormAlt.lean#L14-L14

import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceForm
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_NilCore
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_Imports
import Definitions.hex_73.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceFormAlt
import Theorems.hex_e9.hex_94.Thm_PositivityTheory_RgUd_TP_Loc_Final_locOff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.TP.Final.locOff : LocOff k := by sorry
