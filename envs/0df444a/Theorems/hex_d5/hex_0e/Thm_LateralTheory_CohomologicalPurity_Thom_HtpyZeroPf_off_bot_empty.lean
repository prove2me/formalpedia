-- Prove2me | Theorems.hex_d5.hex_0e.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyZeroPf_off_bot_empty
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.off_bot_empty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:40:30.818959+00:00
-- url     : https://prove2.me/theorems/d50e72f7-699b-553e-a853-ca2aca0c1b7e
-- title:
--   Htpy Zero Pf: off bot empty
-- statement:
--   The Htpy Zero Pf construction uses the off bot empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L14-L21

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.off_bot_empty (B : Type) [CommRing B] (J : Ideal B) (hJ : J = ⊥) : IsEmpty (off B J) := by sorry
