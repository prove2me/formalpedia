-- Prove2me | Theorems.hex_d4.hex_6e.Thm_GlobalTheory_IndLineGL_torusPt_two
-- name    : GlobalTheory.IndLineGL.torusPt_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:33.330595+00:00
-- url     : https://prove2.me/theorems/d46e3ad5-a2df-5429-8749-06212a0695e3
-- title:
--   Ind Line GL: torus Pt two
-- statement:
--   The Ind Line GL construction uses the torus Pt two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L105-L108

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.torusPt_two (m : ℕ) (t₁ t₂ : kˣ) :
    torusPt k m t₁ t₂ 2 = Matrix.GeneralLinearGroup.scalar (Fin (blk3 m 2)) t₂ := by sorry
