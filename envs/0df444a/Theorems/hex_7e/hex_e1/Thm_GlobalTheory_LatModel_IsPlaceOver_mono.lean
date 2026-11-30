-- Prove2me | Theorems.hex_7e.hex_e1.Thm_GlobalTheory_LatModel_IsPlaceOver_mono
-- name    : GlobalTheory.LatModel.IsPlaceOver.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:27:14.667821+00:00
-- url     : https://prove2.me/theorems/7ee1f45f-0500-5898-a6fa-0c776bf38f25
-- title:
--   Is Place Over: mono
-- statement:
--   The Is Place Over construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyOfForall.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyOfForall.lean#L21-L23

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal
open GlobalTheory GlobalTheory.LatModel
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}

theorem GlobalTheory.LatModel.IsPlaceOver.mono {k k' : IntermediateField ℚ ℂ} {R : Subring ℂ} (h : k ≤ k')
    (hR : IsPlaceOver l lam k' R) : IsPlaceOver l lam k R := by sorry
