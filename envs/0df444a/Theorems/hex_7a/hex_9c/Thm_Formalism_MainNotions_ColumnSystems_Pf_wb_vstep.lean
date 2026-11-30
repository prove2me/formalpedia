-- Prove2me | Theorems.hex_7a.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_vstep
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wb_vstep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:13:30.472123+00:00
-- url     : https://prove2.me/theorems/7a9c1f1b-35cb-519a-bf11-443949f59925
-- title:
--   Pf: wb vstep
-- statement:
--   The Pf construction uses the wb vstep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L17-L32

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.wb_vstep (hP : IsPair A Ai Ci mu lam) (a : ℕ) (ha : a < 2 * s + 1) (hv : a = 0 ∨ a % 2 = 1) :
    (∀ t, t < r → wbK mu a t ≤ wbK mu (a + 1) t) ∧ (∀ t, t + 1 < r → wbK mu (a + 1) (t + 1) ≤ wbK mu a t) := by sorry
