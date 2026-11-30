-- Prove2me | Theorems.hex_ae.hex_8c.Thm_GlobalTheory_EZ_Cone_homExt
-- name    : GlobalTheory.EZ.Cone.homExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:31.431597+00:00
-- url     : https://prove2.me/theorems/ae8c91e4-ed59-53ab-917b-950733e210b0
-- title:
--   Cone: hom Ext
-- statement:
--   The Cone construction uses the hom Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitSectionAvoid.lean#L13-L15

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

theorem GlobalTheory.EZ.Cone.homExt {m a : ℕ} {f g : (Δ m) ⟶ (Δ a)}
    (h : ∀ j : Fin (m + 1), (f.toOrderHom j : ℕ) = g.toOrderHom j) : f = g := by sorry
