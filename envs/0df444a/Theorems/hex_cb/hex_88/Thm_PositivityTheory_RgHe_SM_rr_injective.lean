-- Prove2me | Theorems.hex_cb.hex_88.Thm_PositivityTheory_RgHe_SM_rr_injective
-- name    : PositivityTheory.RgHe.SM.rr_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:00:20.467684+00:00
-- url     : https://prove2.me/theorems/cb885f58-c096-5cc3-9153-3b43a7dc6f85
-- title:
--   SM: rr injective
-- statement:
--   The SM construction uses the rr injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L44-L55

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

theorem PositivityTheory.RgHe.SM.rr_injective {ι : Fin (N + 1) → Fin (N + 2)} {z : Fin (N + 2)} (hι : Function.Injective ι) (hz : ∀ a, ι a ≠ z) :
    Function.Injective (rr ι z) := by sorry
