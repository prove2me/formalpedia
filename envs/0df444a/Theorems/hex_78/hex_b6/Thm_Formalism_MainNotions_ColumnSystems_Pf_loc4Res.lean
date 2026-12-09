-- Prove2me | Theorems.hex_78.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Res
-- name    : Formalism.MainNotions.ColumnSystems.Pf.loc4Res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:04:43.960945+00:00
-- url     : https://prove2.me/theorems/78b6fdac-9aa6-5201-a730-07843a4a7c10
-- title:
--   Pf: loc4 Res
-- statement:
--   The Pf construction uses the loc4 Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PsiRes0Ne.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PsiRes0Ne.lean#L71-L71

import Definitions.hex_b8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4ResOfLine
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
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

theorem Formalism.MainNotions.ColumnSystems.Pf.loc4Res : LocalResidueBound := by sorry
