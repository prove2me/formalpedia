-- Prove2me | Theorems.hex_a0.hex_fe.Thm_GlobalTheory_EZ_Cone_cone_bop
-- name    : GlobalTheory.EZ.Cone.cone_bop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:30.43565+00:00
-- url     : https://prove2.me/theorems/a0fe3efc-1448-5a2c-90b2-baa8a980c5a7
-- title:
--   Cone: cone bop
-- statement:
--   The Cone construction uses the cone bop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L91-L93

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Cone
local notation "Δ" n => SimplexCategory.mk n

theorem GlobalTheory.EZ.Cone.cone_bop {a b n : ℕ} (α : (Δ n) ⟶ (Δ a)) (β : (Δ n) ⟶ (Δ b)) :
    cone a b n (bop α β) = bop (cv α) (cv β) := by sorry
