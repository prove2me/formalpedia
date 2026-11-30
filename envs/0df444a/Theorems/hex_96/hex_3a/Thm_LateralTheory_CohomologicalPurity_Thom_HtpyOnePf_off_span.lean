-- Prove2me | Theorems.hex_96.hex_3a.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyOnePf_off_span
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.off_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:09.611878+00:00
-- url     : https://prove2.me/theorems/963a8c62-33ac-51e2-8fd7-853fddfddaf0
-- title:
--   Htpy One Pf: off span
-- statement:
--   The Htpy One Pf construction uses the off span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L25-L29

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_3d.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyOnePf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.off_span (A : Type) [CommRing A] (x : A) :
    off A (Ideal.span {x}) = PrimeSpectrum.basicOpen x := by sorry
