-- Prove2me | Theorems.hex_bc.hex_25.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_mono
-- name    : GlobalTheory.AlmostEt.Inhab.isDerOn_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:43.871431+00:00
-- url     : https://prove2.me/theorems/bc2508f2-4aed-569e-bd8d-2642f5588df0
-- title:
--   Inhab: is Der On mono
-- statement:
--   The Inhab construction uses the is Der On mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L76-L78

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

theorem GlobalTheory.AlmostEt.Inhab.isDerOn_mono {B C : Subalgebra A S} (h : B ≤ C) {D : S → M} (hD : IsDerOn C D) :
    IsDerOn B D := by sorry
