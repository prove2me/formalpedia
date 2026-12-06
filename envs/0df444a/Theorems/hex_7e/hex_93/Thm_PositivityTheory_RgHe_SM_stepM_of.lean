-- Prove2me | Theorems.hex_7e.hex_93.Thm_PositivityTheory_RgHe_SM_stepM_of
-- name    : PositivityTheory.RgHe.SM.stepM_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:44:23.074643+00:00
-- url     : https://prove2.me/theorems/7e934cac-b0c8-5120-8736-c791764e0a68
-- title:
--   SM: step M of
-- statement:
--   The SM construction uses the step M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ModelWalkOfInputs.lean#L20-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ModelWalkOfInputs.lean#L20-L119

import Definitions.hex_69.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ExistsDs
import Definitions.hex_a1.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_NonVanishing
import Definitions.hex_a3.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpaces
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
import Definitions.hex_2c.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_EmbRow
import Definitions.hex_34.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ModelWalkOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
set_option maxHeartbeats 1600000

theorem PositivityTheory.RgHe.SM.stepM_of (hKey : KeyId) (hZ : Zero) (hPhi : PhiEq) (hIrr : Irr) :
    Models → OfInt → Seed → DecEx2 → StepM := by sorry
