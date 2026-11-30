-- Prove2me | Theorems.hex_8c.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_shape
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wb_shape
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:13:52.464403+00:00
-- url     : https://prove2.me/theorems/8c63bbed-7be0-5525-b235-a03e33bded82
-- title:
--   Pf: wb shape
-- statement:
--   The Pf construction uses the wb shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L68-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L68-L116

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

theorem Formalism.MainNotions.ColumnSystems.Pf.wb_shape (hP : IsPair A Ai Ci mu lam) (hr : 2 * s + 1 ≤ r) (i : ℕ) (hi : i ≤ s) :
    (∀ t, t < i → 0 ≤ wbK mu (2 * i + 1) t) ∧ (∀ t, i ≤ t → t + i < r → wbK mu (2 * i + 1) t = 0) ∧
      (∀ t, r ≤ t + i → wbK mu (2 * i + 1) t ≤ 0) := by sorry
