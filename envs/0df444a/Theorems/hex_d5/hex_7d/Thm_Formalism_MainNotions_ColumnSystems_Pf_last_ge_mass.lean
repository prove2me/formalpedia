-- Prove2me | Theorems.hex_d5.hex_7d.Thm_Formalism_MainNotions_ColumnSystems_Pf_last_ge_mass
-- name    : Formalism.MainNotions.ColumnSystems.Pf.last_ge_mass
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:26.975104+00:00
-- url     : https://prove2.me/theorems/d57d59b6-d1f7-5316-a2fd-b57765f4668a
-- title:
--   Pf: last ge mass
-- statement:
--   The Pf construction uses the last ge mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L44-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L44-L61

import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Definitions.hex_5a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseThresholdRatioConsecutive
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
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.last_ge_mass (hP : IsPair A Ai Ci mu lam) (hr : 1 ≤ r) (i : ℕ) (hi : i < s) :
    -wbK mu (2 * i + 3) (r - 1) ≤ ∑ x : Fin s, if x.val < i + 1 then (Ci x : ℤ) else 0 := by sorry
