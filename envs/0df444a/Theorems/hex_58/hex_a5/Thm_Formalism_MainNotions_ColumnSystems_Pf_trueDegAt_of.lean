-- Prove2me | Theorems.hex_58.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_trueDegAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.trueDegAt_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:14.865592+00:00
-- url     : https://prove2.me/theorems/58a5a9cb-890b-5c5c-9538-b64570204df7
-- title:
--   Pf: true Deg At of
-- statement:
--   The Pf construction uses the true Deg At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFTrueDeg.lean#L221-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFTrueDeg.lean#L221-L230

import Definitions.hex_96.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultAt
import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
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
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.trueDegAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hO : OPlusAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    TrueDegAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
