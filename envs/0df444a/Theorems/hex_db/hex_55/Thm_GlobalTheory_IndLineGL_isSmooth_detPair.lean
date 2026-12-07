-- Prove2me | Theorems.hex_db.hex_55.Thm_GlobalTheory_IndLineGL_isSmooth_detPair
-- name    : GlobalTheory.IndLineGL.isSmooth_detPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:41:20.132209+00:00
-- url     : https://prove2.me/theorems/db55f908-c2d1-5e38-b136-94a1dd4b53c4
-- title:
--   Ind Line GL: is Smooth det Pair
-- statement:
--   The Ind Line GL construction uses the is Smooth det Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L121-L126

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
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

theorem GlobalTheory.IndLineGL.isSmooth_detPair (a a' : ℕ) {α₀ β₀ : kˣ →* ℂˣ} (hα : IsSmoothChar α₀) (hβ : IsSmoothChar β₀) :
    IsSmooth (detPair k a a' α₀ β₀) := by sorry
