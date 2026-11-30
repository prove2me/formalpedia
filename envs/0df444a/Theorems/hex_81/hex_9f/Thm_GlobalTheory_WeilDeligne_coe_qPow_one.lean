-- Prove2me | Theorems.hex_81.hex_9f.Thm_GlobalTheory_WeilDeligne_coe_qPow_one
-- name    : GlobalTheory.WeilDeligne.coe_qPow_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T15:09:06.957384+00:00
-- url     : https://prove2.me/theorems/819f335f-abdb-487f-a30d-f1b771c5c5af
-- title:
--   Weil Deligne: coe q Pow one
-- statement:
--   The Weil Deligne construction uses the coe q Pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsNotCongPow.lean#L276-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsNotCongPow.lean#L276-L276

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable (h : IsPlaceOver A w)
variable {h}
variable [IsAlgClosure E Ω]
omit [IsAlgClosure E Ω]

theorem GlobalTheory.WeilDeligne.coe_qPow_one : (qPow w 1 : ℂ) = ((normV w : ℕ) : ℂ) := by sorry
