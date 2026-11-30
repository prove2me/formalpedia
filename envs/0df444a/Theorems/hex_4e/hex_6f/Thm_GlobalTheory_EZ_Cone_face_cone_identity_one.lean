-- Prove2me | Theorems.hex_4e.hex_6f.Thm_GlobalTheory_EZ_Cone_face_cone_identity_one
-- name    : GlobalTheory.EZ.Cone.face_cone_identity_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:30.895015+00:00
-- url     : https://prove2.me/theorems/4e6ff9b6-6301-5b61-900b-dcb588fe5414
-- title:
--   Cone: face cone identity one
-- statement:
--   The Cone construction uses the face cone identity one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L66-L72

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

theorem GlobalTheory.EZ.Cone.face_cone_identity_one {a : ℕ} (f : (Δ 0) ⟶ (Δ a)) : fc 1 0 1 ≫ cv f = idc a 0 := by sorry
