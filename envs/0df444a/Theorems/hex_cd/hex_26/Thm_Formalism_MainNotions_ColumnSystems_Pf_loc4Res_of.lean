-- Prove2me | Theorems.hex_cd.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Res_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.loc4Res_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:29:36.045899+00:00
-- url     : https://prove2.me/theorems/cd264e0e-1335-5660-8441-2b86a030a6bc
-- title:
--   Pf: loc4 Res of
-- statement:
--   The Pf construction uses the loc4 Res of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Loc4ResOfLine.lean#L33-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Loc4ResOfLine.lean#L33-L49

import Definitions.hex_51.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4DivOf
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_b8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4ResOfLine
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

theorem Formalism.MainNotions.ColumnSystems.Pf.loc4Res_of (hP : ResPowAt) (hT : ResTelAt) (hL : ResLineAt) : LocalResidueBound := by sorry
