-- Prove2me | Theorems.hex_bd.hex_e2.Thm_PositivityTheory_RgUd_TP_Nil_Four_fourQ
-- name    : PositivityTheory.RgUd.TP.Nil.Four.fourQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:05.014631+00:00
-- url     : https://prove2.me/theorems/bde2df0f-6073-5fd1-a057-6d8d07ba71e8
-- title:
--   Four: four Q
-- statement:
--   The Four construction uses the four Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/SuppCongr.lean#L40-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/SuppCongr.lean#L40-L156

import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
import Definitions.hex_60.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_SuppCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable (k)

theorem PositivityTheory.RgUd.TP.Nil.Four.fourQ : FourQ k := by sorry
