-- Prove2me | Theorems.hex_78.hex_3b.Thm_PositivityTheory_RgGu_NR_Sig_inv_smul
-- name    : PositivityTheory.RgGu.NR.Sig.inv_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:35:58.205847+00:00
-- url     : https://prove2.me/theorems/783b00d0-7c37-5efc-81a8-846ee4ea3286
-- title:
--   Sig: inv smul
-- statement:
--   The Sig construction uses the inv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L265-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L265-L267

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
variable {I : Type} {ι : I → I} {T : I → Module.End ℂ W}
omit [FiniteDimensional ℂ W]

theorem PositivityTheory.RgGu.NR.Sig.inv_smul {B : Sq W} (h : Inv ι T B) (c : ℂ) : Inv ι T (c • B) := by sorry
