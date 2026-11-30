-- Prove2me | Theorems.hex_b9.hex_20.Thm_Formalism_MainNotions_flipOneThree_Pf_threshold_density_facts
-- name    : Formalism.MainNotions.flipOneThree.Pf.threshold_density_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:04:24.451917+00:00
-- url     : https://prove2.me/theorems/b920a763-4d6c-50b5-848d-7334331d5773
-- title:
--   Pf: threshold density facts
-- statement:
--   The Pf construction uses the threshold density facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdDensityFacts.lean#L16-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdDensityFacts.lean#L16-L237

import Definitions.hex_fd.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensAbs
import Definitions.hex_17.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdDensityFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.flipOneThree.Pf.threshold_density_facts (K : Cst) (hK : K.Pos) : TransportedAlt K (fun _ => DensityNumericalFacts K) := by sorry
