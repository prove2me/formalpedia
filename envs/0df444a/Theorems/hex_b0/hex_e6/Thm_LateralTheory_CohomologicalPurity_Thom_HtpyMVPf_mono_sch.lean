-- Prove2me | Theorems.hex_b0.hex_e6.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyMVPf_mono_sch
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.mono_sch
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:30.005144+00:00
-- url     : https://prove2.me/theorems/b0e66d28-6aef-4e6e-838d-bad60fc4aa21
-- title:
--   Htpy MVPf: mono sch
-- statement:
--   The Htpy MVPf construction uses the mono sch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L32-L40

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyMVPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.mono_sch {Y Z : Scheme.{0}} (f : Y ⟶ Z) [Mono f] : Mono (sch.map f) := by sorry
