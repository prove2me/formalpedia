-- Prove2me | Theorems.hex_5e.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_Pcap
-- name    : Formalism.MainNotions.ColumnSystems.Pf.SegHyp.Pcap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:13.612799+00:00
-- url     : https://prove2.me/theorems/5eb7007b-7920-588d-bdeb-325ab599a278
-- title:
--   Seg Hyp: Pcap
-- statement:
--   The Seg Hyp construction uses the Pcap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L127-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L127-L201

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
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}

theorem Formalism.MainNotions.ColumnSystems.Pf.SegHyp.Pcap (H : SegHyp p S b' de be aS Q) (b : SegBlock s r) (i : Fin s) :
    (p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ) ≤ (S.a : ℝ) / (p : ℝ) ^ (S.d i) + 2 * (b' / p) := by sorry
