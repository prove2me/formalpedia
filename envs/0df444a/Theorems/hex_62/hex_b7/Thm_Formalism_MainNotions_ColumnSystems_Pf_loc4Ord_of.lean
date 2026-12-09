-- Prove2me | Theorems.hex_62.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Ord_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.loc4Ord_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T05:45:10.387088+00:00
-- url     : https://prove2.me/theorems/62b725e5-3809-5a88-af7a-daf2a28e0396
-- title:
--   Pf: loc4 Ord of
-- statement:
--   The Pf construction uses the loc4 Ord of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LiftSubstStart.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LiftSubstStart.lean#L43-L50

import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Definitions.hex_b1.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LiftSubstStart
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.ColumnSystems.Pf.loc4Ord_of (h : LocalDivisibilityBound) : LocalOrderBound := by sorry
