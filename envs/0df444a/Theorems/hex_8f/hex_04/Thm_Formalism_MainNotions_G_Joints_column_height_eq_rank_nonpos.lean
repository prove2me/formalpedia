-- Prove2me | Theorems.hex_8f.hex_04.Thm_Formalism_MainNotions_G_Joints_column_height_eq_rank_nonpos
-- name    : Formalism.MainNotions.G.Joints.column_height_eq_rank_nonpos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:23.740657+00:00
-- url     : https://prove2.me/theorems/8f04785b-48c0-5244-a983-92c8e7c8342a
-- title:
--   Joints: column height eq rank nonpos
-- statement:
--   The Joints construction uses the column height eq rank nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L769-L798
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L769-L798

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

theorem Formalism.MainNotions.G.Joints.column_height_eq_rank_nonpos {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (c : ℤ)
    (hc : c ≤ 0) (hcov : ∀ i, IsUsed P.mu c i → LL.vec i = true) :
    ∀ k (hk : k < N + 1), colH (P.mu ⟨k, hk⟩) c = r := by sorry
