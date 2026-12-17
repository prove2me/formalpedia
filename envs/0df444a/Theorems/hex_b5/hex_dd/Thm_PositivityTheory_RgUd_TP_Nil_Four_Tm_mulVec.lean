-- Prove2me | Theorems.hex_b5.hex_dd.Thm_PositivityTheory_RgUd_TP_Nil_Four_Tm_mulVec
-- name    : PositivityTheory.RgUd.TP.Nil.Four.Tm_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:57:57.666902+00:00
-- url     : https://prove2.me/theorems/b5dd9af7-0fb4-5044-b409-ed2c517b0776
-- title:
--   Four: Tm mul Vec
-- statement:
--   The Four construction uses the Tm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L17-L19

import Definitions.hex_86.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_PartialFourierFirstCoordinates
import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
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

theorem PositivityTheory.RgUd.TP.Nil.Four.Tm_mulVec {m : ℕ} (t : kˣ) (u : Fin m → k) : (Tm m t).val *ᵥ u = (t : k) • u := by sorry
