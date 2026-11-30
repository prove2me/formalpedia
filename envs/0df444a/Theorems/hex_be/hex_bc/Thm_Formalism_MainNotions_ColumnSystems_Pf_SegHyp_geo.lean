-- Prove2me | Theorems.hex_be.hex_bc.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_geo
-- name    : Formalism.MainNotions.ColumnSystems.Pf.SegHyp.geo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:08.311888+00:00
-- url     : https://prove2.me/theorems/bebc2af5-4eaf-5fa0-8ace-c82f3077d090
-- title:
--   Seg Hyp: geo
-- statement:
--   The Seg Hyp construction uses the geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PolyUpperBoundDelta.lean#L69-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PolyUpperBoundDelta.lean#L69-L102

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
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
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}

theorem Formalism.MainNotions.ColumnSystems.Pf.SegHyp.geo (H : SegHyp p S b' de be aS Q) : ∑ i : Fin s, 1 / (p : ℝ) ^ (S.G - S.d i) ≤ 5 / 4 / (p : ℝ) := by sorry
