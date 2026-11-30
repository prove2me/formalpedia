-- Prove2me | Theorems.hex_a4.hex_92.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_coarseC_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pc_coarseC_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:38.631435+00:00
-- url     : https://prove2.me/theorems/a4922a8e-0584-5a6b-900a-919fd106e23f
-- title:
--   Pf: pc coarse C mul
-- statement:
--   The Pf construction uses the pc coarse C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L221-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L221-L226

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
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

theorem Formalism.MainNotions.ColumnSystems.Pf.pc_coarseC_mul {s r : ℕ} (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r) (i : Fin s) :
    (coarseC p S aTop b i : ℝ) * (p : ℝ) ^ (S.G - S.d i) ≤ (aTop i : ℝ) := by sorry
