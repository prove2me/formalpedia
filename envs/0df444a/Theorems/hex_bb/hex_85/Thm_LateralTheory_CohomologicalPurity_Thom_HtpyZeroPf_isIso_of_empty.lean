-- Prove2me | Theorems.hex_bb.hex_85.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyZeroPf_isIso_of_empty
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.isIso_of_empty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:40:29.237608+00:00
-- url     : https://prove2.me/theorems/bb8512b9-fb34-57c7-b0a1-6379b7339b25
-- title:
--   Htpy Zero Pf: is Iso of empty
-- statement:
--   The Htpy Zero Pf construction uses the is Iso of empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L23-L24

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

theorem LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.isIso_of_empty {X Y : Scheme.{0}} (f : X ⟶ Y) [IsEmpty X] [IsEmpty Y] : IsIso f := by sorry
