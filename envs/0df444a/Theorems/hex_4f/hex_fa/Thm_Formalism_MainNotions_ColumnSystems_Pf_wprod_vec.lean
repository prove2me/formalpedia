-- Prove2me | Theorems.hex_4f.hex_fa.Thm_Formalism_MainNotions_ColumnSystems_Pf_wprod_vec
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wprod_vec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:43.227541+00:00
-- url     : https://prove2.me/theorems/4ffa6165-8789-5cd9-b773-93e54d75bf5f
-- title:
--   Pf: wprod vec
-- statement:
--   The Pf construction uses the wprod vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L49-L70

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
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

theorem Formalism.MainNotions.ColumnSystems.Pf.wprod_vec (m d : ℕ) : wprod (m + 1) (fun i => if i = 0 then d else 0) = ((d + m).choose m : ℚ) := by sorry
