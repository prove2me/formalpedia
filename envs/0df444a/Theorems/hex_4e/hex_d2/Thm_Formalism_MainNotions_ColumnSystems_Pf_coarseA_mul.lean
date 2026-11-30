-- Prove2me | Theorems.hex_4e.hex_d2.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarseA_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.coarseA_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:56:22.323939+00:00
-- url     : https://prove2.me/theorems/4ed20a55-1b8f-43f8-b12e-971288e35ecd
-- title:
--   Pf: coarse A mul
-- statement:
--   The Pf construction uses the coarse A mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L13-L18

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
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
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.coarseA_mul (p : ℕ) (S : SegData s) (b : SegBlock s r) (i : Fin s) :
    (coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i) ≤ (S.bTop i : ℝ) := by sorry
