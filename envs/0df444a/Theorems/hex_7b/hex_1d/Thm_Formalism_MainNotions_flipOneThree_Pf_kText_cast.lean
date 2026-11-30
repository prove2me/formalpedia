-- Prove2me | Theorems.hex_7b.hex_1d.Thm_Formalism_MainNotions_flipOneThree_Pf_kText_cast
-- name    : Formalism.MainNotions.flipOneThree.Pf.kText_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:00:16.359956+00:00
-- url     : https://prove2.me/theorems/7b1d7beb-bc01-5873-a019-fd291d0c6e8d
-- title:
--   Pf: k Text cast
-- statement:
--   The Pf construction uses the k Text cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L67-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L67-L92

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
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
open Classical

theorem Formalism.MainNotions.flipOneThree.Pf.kText_cast (K : Cst) (X : Dat) (R : RS X.p X.n') (hbl : 0 ≤ X.bl) (A B : X.TT → ℕ) :
    X.kText K R (fun s => (A s : ℤ)) (fun s => (B s : ℤ)) =
      (if (∀ s, X.a + X.ccl ≤ A s ∧ X.lb + X.ccl ≤ B s) then
        X.kF K R (fun s => A s - X.ccl) (fun s => B s - X.ccl) else 1) +
      2 * X.kF K R (fun s => A s + X.ccl) (fun s => B s + X.ccl) + 12 * X.N * X.k * X.ccl / X.b' := by sorry
