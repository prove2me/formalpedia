-- Prove2me | Theorems.hex_68.hex_4d.Thm_PositivityTheory_RgHe_SM_rr_succAbove
-- name    : PositivityTheory.RgHe.SM.rr_succAbove
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:00:20.341192+00:00
-- url     : https://prove2.me/theorems/684df03b-6f45-54f3-bffb-cd7533b295e6
-- title:
--   SM: rr succ Above
-- statement:
--   The SM construction uses the rr succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L60-L70

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_ed.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {N : ℕ}

theorem PositivityTheory.RgHe.SM.rr_succAbove (ι : Fin (N + 1) → Fin (N + 2)) (z : Fin (N + 2)) (c : Fin (N + 1)) :
    rr ι z ∘ (Fin.castSucc c).succAbove = Fin.lastCases (motive := fun _ => Fin (N + 2)) z (ι ∘ c.succAbove) := by sorry
