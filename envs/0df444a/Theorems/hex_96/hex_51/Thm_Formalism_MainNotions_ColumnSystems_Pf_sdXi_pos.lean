-- Prove2me | Theorems.hex_96.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_sdXi_pos
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sdXi_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:23:32.919416+00:00
-- url     : https://prove2.me/theorems/96512f60-a93a-5852-a34e-19465dad8ff0
-- title:
--   Pf: sd Xi pos
-- statement:
--   The Pf construction uses the sd Xi pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L123-L125

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.sdXi_pos (r g : ℕ) (hr : 1 ≤ r) : 0 < sdXi r g := by sorry
