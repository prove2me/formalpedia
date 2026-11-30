-- Prove2me | Theorems.hex_7b.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_top_shape
-- name    : Formalism.MainNotions.flipOneThree.Pf.top_shape
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:06:42.194349+00:00
-- url     : https://prove2.me/theorems/7b0cec56-12e2-5ddc-9ac6-9c703430ac50
-- title:
--   Pf: top shape
-- statement:
--   The Pf construction uses the top shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L147-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L147-L170

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.top_shape {n' mm : ℕ} (TT : Finset (Fin n')) (aw bw : Fin n' → ℤ) (ccl : ℕ)
    (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (hB : IsBaseWeight TT aw bw ccl lam0) (s : Fin n') (hs : s ∈ TT) :
    lamAt lam0 s 0 = (if Even s.val then aw s else bw s) ∧
    lamAt lam0 s (Fin.last (mm + 1)) = -(if Even s.val then bw s else aw s) ∧
    ∀ j : Fin mm, |lamAt lam0 s j.castSucc.succ| ≤ ccl := by sorry
