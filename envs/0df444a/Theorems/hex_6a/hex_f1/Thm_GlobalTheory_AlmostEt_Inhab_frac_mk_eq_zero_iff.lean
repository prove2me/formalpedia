-- Prove2me | Theorems.hex_6a.hex_f1.Thm_GlobalTheory_AlmostEt_Inhab_frac_mk_eq_zero_iff
-- name    : GlobalTheory.AlmostEt.Inhab.frac_mk_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:08.885489+00:00
-- url     : https://prove2.me/theorems/6af15a6e-6a4b-5d83-ae70-dedf1093301e
-- title:
--   Inhab: frac mk eq zero iff
-- statement:
--   The Inhab construction uses the frac mk eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L215-L218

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
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.AlmostEt.Inhab.frac_mk_eq_zero_iff (x : Ω) :
    (Submodule.Quotient.mk x : Frac p Ω) = 0 ↔ IsInt p x := by sorry
