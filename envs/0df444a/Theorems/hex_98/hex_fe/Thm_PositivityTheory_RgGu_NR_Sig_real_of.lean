-- Prove2me | Theorems.hex_98.hex_fe.Thm_PositivityTheory_RgGu_NR_Sig_real_of
-- name    : PositivityTheory.RgGu.NR.Sig.real_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:36:48.995885+00:00
-- url     : https://prove2.me/theorems/98fed664-6bca-53b4-a427-ef2752facb46
-- title:
--   Sig: real of
-- statement:
--   The Sig construction uses the real of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L144-L154

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I : Type} (ι : I → I) (T : I → Module.End ℂ W)
variable {ι T}

theorem PositivityTheory.RgGu.NR.Sig.real_of {B₀ B : Sq W} (h0 : B₀ ≠ 0) (hh0 : Herm B₀) (hh : Herm B) (c : ℂ) (hc : B = c • B₀) :
    starRingEnd ℂ c = c := by sorry
