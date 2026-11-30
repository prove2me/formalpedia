-- Prove2me | Theorems.hex_59.hex_ca.Thm_GlobalTheory_EZ_Cone_face_cone_identity_zero
-- name    : GlobalTheory.EZ.Cone.face_cone_identity_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:31.243459+00:00
-- url     : https://prove2.me/theorems/59caf2d8-3c10-59dd-93bf-fb9a55028ef8
-- title:
--   Cone: face cone identity zero
-- statement:
--   The Cone construction uses the face cone identity zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L42-L48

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

theorem GlobalTheory.EZ.Cone.face_cone_identity_zero {m a : ℕ} (f : (Δ m) ⟶ (Δ a)) : fc (m + 1) m 0 ≫ cv f = f := by sorry
