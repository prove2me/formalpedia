-- Prove2me | Theorems.hex_62.hex_45.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_zero
-- name    : GlobalTheory.AlmostEt.Inhab.isDerOn_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:37:51.230601+00:00
-- url     : https://prove2.me/theorems/624555e6-04b5-45a9-90ea-6c017c5ef018
-- title:
--   Inhab: is Der On zero
-- statement:
--   The Inhab construction uses the is Der On zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L73-L74

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]

theorem GlobalTheory.AlmostEt.Inhab.isDerOn_zero (B : Subalgebra A S) : IsDerOn B (fun _ : S => (0 : M)) := by sorry
