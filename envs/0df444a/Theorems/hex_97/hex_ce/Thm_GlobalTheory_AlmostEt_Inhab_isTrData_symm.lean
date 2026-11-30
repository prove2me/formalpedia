-- Prove2me | Theorems.hex_97.hex_ce.Thm_GlobalTheory_AlmostEt_Inhab_isTrData_symm
-- name    : GlobalTheory.AlmostEt.Inhab.isTrData_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:22.120997+00:00
-- url     : https://prove2.me/theorems/97cea273-be97-497b-b287-4134422216f6
-- title:
--   Inhab: is Tr Data symm
-- statement:
--   The Inhab construction uses the is Tr Data symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L97-L104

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

theorem GlobalTheory.AlmostEt.Inhab.isTrData_symm {B C : Subalgebra A S} {tr : S → S} {n : ℕ} {a b : Fin n → S} {e : S}
    (h : IsTrData B C tr a b e) : IsTrData B C tr b a e := by sorry
