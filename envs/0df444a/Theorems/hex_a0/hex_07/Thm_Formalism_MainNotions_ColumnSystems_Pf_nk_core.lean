-- Prove2me | Theorems.hex_a0.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_core
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nk_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:34.704033+00:00
-- url     : https://prove2.me/theorems/a007775e-729e-5ee3-a2d1-bb1e17e3c76d
-- title:
--   Pf: nk core
-- statement:
--   The Pf construction uses the nk core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L39-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L39-L77

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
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

theorem Formalism.MainNotions.ColumnSystems.Pf.nk_core {s : ℕ} (r : ℕ) (hr : 1 ≤ r) (L A : ℕ) (R n Ai Ci : Fin s → ℕ) (θ : ℝ) (hθ : 0 ≤ θ)
    (H : ((L : ℝ) + r) * (∏ i, ((R i : ℝ) + r)) * (∏ i, ((n i : ℝ) + r)) ≤
      θ * ((A : ℝ) * (∏ i, (Ai i : ℝ)) * ∏ i, (Ci i : ℝ))) :
    (sdXi r L : ℝ) * (∏ i, (sdXi r (R i) : ℝ)) * (∏ i, (sdXi r (n i) : ℝ)) ≤
      θ ^ (r - 1) * ((sdXi r A : ℝ) * (∏ i, (sdXi r (Ai i) : ℝ)) * ∏ i, (sdXi r (Ci i) : ℝ)) := by sorry
