-- Prove2me | Theorems.hex_d3.hex_cf.Thm_PositivityTheory_RgHe_SM_qminor_comp
-- name    : PositivityTheory.RgHe.SM.qminor_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:35.52848+00:00
-- url     : https://prove2.me/theorems/d3cf52ff-4d3e-5a83-8f4b-fd3cb944f2b7
-- title:
--   SM: qminor comp
-- statement:
--   The SM construction uses the qminor comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean#L17-L24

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
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem PositivityTheory.RgHe.SM.qminor_comp {n m t : ℕ} (E : Fin n → Fin n → A) (ι : Fin m → Fin n) (hι : Function.Injective ι)
    (a b : Fin t → Fin m) (u : ℂ) :
    qminor (fun x y => E (ι x) (ι y)) a b u = qminor E (ι ∘ a) (ι ∘ b) u := by sorry
