-- Prove2me | Theorems.hex_8b.hex_17.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_algebraMap_mul
-- name    : GlobalTheory.AlmostEt.Inhab.isDerOn_algebraMap_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:57.727538+00:00
-- url     : https://prove2.me/theorems/8b171787-b5f9-4692-9bf7-1a2b6e14f678
-- title:
--   Inhab: is Der On algebra Map mul
-- statement:
--   The Inhab construction uses the is Der On algebra Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L80-L82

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

theorem GlobalTheory.AlmostEt.Inhab.isDerOn_algebraMap_mul {B : Subalgebra A S} {D : S → M} (hD : IsDerOn B D) (a : A)
    {x : S} (hx : x ∈ B) : D (algebraMap A S a * x) = algebraMap A S a • D x := by sorry
