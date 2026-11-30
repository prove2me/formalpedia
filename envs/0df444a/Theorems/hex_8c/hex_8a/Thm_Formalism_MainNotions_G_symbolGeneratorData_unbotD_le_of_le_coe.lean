-- Prove2me | Theorems.hex_8c.hex_8a.Thm_Formalism_MainNotions_G_symbolGeneratorData_unbotD_le_of_le_coe
-- name    : Formalism.MainNotions.G.symbolGeneratorData.unbotD_le_of_le_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:46.747126+00:00
-- url     : https://prove2.me/theorems/8c8a7c82-c8d5-5181-aab8-0f158008865f
-- title:
--   symbol Generator Data: unbot D le of le coe
-- statement:
--   The symbol Generator Data construction uses the unbot D le of le coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L26-L29

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.symbolGeneratorData.unbotD_le_of_le_coe {x : WithBot ℤ} {c d : ℤ} (h : x ≤ ((c : ℤ) : WithBot ℤ)) (hd : d ≤ c) : x.unbotD d ≤ c := by sorry
