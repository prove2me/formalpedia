-- Prove2me | Theorems.hex_8e.hex_b7.Thm_Formalism_MainNotions_G_Joints_mem_colRange
-- name    : Formalism.MainNotions.G.Joints.mem_colRange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:31.755055+00:00
-- url     : https://prove2.me/theorems/8eb785e3-007e-56d3-8321-70115aad48a6
-- title:
--   Joints: mem col Range
-- statement:
--   The Joints construction uses the mem col Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L543-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L543-L551

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.mem_colRange {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) {i1 i2 : Fin (N + 1)} {a a' : Fin n} {c : ℤ}
    (h1 : mu i1 a < c) (h2 : c ≤ mu i2 a') : c ∈ colRange mu := by sorry
