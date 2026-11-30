-- Prove2me | Theorems.hex_c3.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_poly_U
-- name    : Formalism.MainNotions.ColumnSystems.Pf.poly_U
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:17:51.897914+00:00
-- url     : https://prove2.me/theorems/c3f43533-b0bf-570b-b08d-27fd67c3c11e
-- title:
--   Pf: poly U
-- statement:
--   The Pf construction uses the poly U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L42-L50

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

theorem Formalism.MainNotions.ColumnSystems.Pf.poly_U {de ε be : ℝ} (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6) (hbe : be ≤ de / 2 - 18 * ε) :
    1 ≤ (1 - be - ε) * ((1 - de) * (1 + 2 * de)) := by sorry
