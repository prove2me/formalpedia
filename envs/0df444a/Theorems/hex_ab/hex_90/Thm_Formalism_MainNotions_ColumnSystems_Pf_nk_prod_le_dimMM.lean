-- Prove2me | Theorems.hex_ab.hex_90.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_prod_le_dimMM
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nk_prod_le_dimMM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:34.680261+00:00
-- url     : https://prove2.me/theorems/ab90f74a-3bf3-5592-a2ed-e4ca6388c928
-- title:
--   Pf: nk prod le dim MM
-- statement:
--   The Pf construction uses the nk prod le dim MM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L100-L109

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

theorem Formalism.MainNotions.ColumnSystems.Pf.nk_prod_le_dimMM {s : ℕ} (m : ℕ) (hm : 1 ≤ m) (A : ℕ) (Ai Ci : Fin s → ℕ) :
    (sdXi m A : ℝ) * (∏ i, (sdXi m (Ai i) : ℝ)) * (∏ i, (sdXi m (Ci i) : ℝ)) ≤ (dimMM (m + 1) (A : ℤ) Ai Ci : ℝ) := by sorry
