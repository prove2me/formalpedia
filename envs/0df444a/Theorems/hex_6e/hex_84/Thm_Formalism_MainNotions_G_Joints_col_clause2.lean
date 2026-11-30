-- Prove2me | Theorems.hex_6e.hex_84.Thm_Formalism_MainNotions_G_Joints_col_clause2
-- name    : Formalism.MainNotions.G.Joints.col_clause2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:21.418129+00:00
-- url     : https://prove2.me/theorems/6e849a61-f5fb-50fc-a9b6-8e1f6b29bc72
-- title:
--   Joints: col clause2
-- statement:
--   The Joints construction uses the col clause2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L708-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L708-L711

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

theorem Formalism.MainNotions.G.Joints.col_clause2 {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (i : Fin N) :
    ((colRange P.mu).filter fun c => IsUsed P.mu c i).card = d i := by sorry
