-- Prove2me | Theorems.hex_6a.hex_32.Thm_Formalism_MainNotions_Pf14_weylDim_dual
-- name    : Formalism.MainNotions.Pf14.weylDim_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:15:50.873772+00:00
-- url     : https://prove2.me/theorems/6a32709a-f3c4-5a89-8292-0942018089e5
-- title:
--   Pf14: weyl Dim dual
-- statement:
--   The Pf14 construction uses the weyl Dim dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/WeylDimShift.lean#L71-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/WeylDimShift.lean#L71-L100

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b0.hex_ac.Def_Formalism_PolynomialDimension_MultinomialDepth_FrameMultinomialBoundHolds
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.CountingSumsFrames

theorem Formalism.MainNotions.Pf14.weylDim_dual (n : ℕ) (lam : Fin n → ℤ) : weylDim n (fun i => -lam i.rev) = weylDim n lam := by sorry
