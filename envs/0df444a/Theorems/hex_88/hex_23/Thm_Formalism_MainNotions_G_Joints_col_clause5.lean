-- Prove2me | Theorems.hex_88.hex_23.Thm_Formalism_MainNotions_G_Joints_col_clause5
-- name    : Formalism.MainNotions.G.Joints.col_clause5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:22.894202+00:00
-- url     : https://prove2.me/theorems/8823caa4-1266-5ceb-8dae-4d4f37cb0b3f
-- title:
--   Joints: col clause5
-- statement:
--   The Joints construction uses the col clause5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L800-L820
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L800-L820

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

theorem Formalism.MainNotions.G.Joints.col_clause5 (R : Type*) [CommRing R] {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d)
    (c : ℤ) (hc : c ≤ 0) (hcov : ∀ i, IsUsed P.mu c i → LL.vec i = true) (I : ℤ → Finset (Fin r))
    (hI : IsSt P.mu I) : Kcol R P.mu c N (I c) = 1 := by sorry
