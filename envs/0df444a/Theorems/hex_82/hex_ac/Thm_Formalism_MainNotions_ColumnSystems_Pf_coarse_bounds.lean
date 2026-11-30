-- Prove2me | Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
-- name    : Formalism.MainNotions.ColumnSystems.Pf.coarse_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:05:04.742853+00:00
-- url     : https://prove2.me/theorems/82ac5f68-fe2c-4417-b790-45a734337a64
-- title:
--   Pf: coarse bounds
-- statement:
--   The Pf construction uses the coarse bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L11-L25

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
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

theorem Formalism.MainNotions.ColumnSystems.Pf.coarse_bounds {r : ℕ} (g P : ℕ) (f : Fin (r + 1) → ℕ) (hf : ∀ c, f c < P) (hs : ∑ c, f c ≤ g)
    (hd : P ∣ g - ∑ c, f c) :
    (((g - ∑ c, f c) / P : ℕ) : ℝ) * P ≤ g ∧
      (g : ℝ) - ((r : ℝ) + 1) * P < (((g - ∑ c, f c) / P : ℕ) : ℝ) * P := by sorry
