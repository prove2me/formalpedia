-- Prove2me | Theorems.hex_87.hex_8f.Thm_Formalism_MainNotions_G_Joints_col_clause1
-- name    : Formalism.MainNotions.G.Joints.col_clause1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:49:59.122786+00:00
-- url     : https://prove2.me/theorems/878ff0e4-4b0e-48e1-8cf1-b22435f9b456
-- title:
--   Joints: col clause1
-- statement:
--   The Joints construction uses the col clause1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L700-L706
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L700-L706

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

theorem Formalism.MainNotions.G.Joints.col_clause1 (R : Type*) [CommRing R] {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ)
    (Jc : Finset (Fin n)) (i : Fin N) : ∀ m ∈ (Kcol R mu c N Jc).support,
      multideg m i = if IsUsed mu c i then 1 else 0 := by sorry
