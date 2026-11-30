-- Prove2me | Theorems.hex_80.hex_28.Thm_Formalism_MainNotions_AuxBlock8_Pf_inBand_of_inBand0
-- name    : Formalism.MainNotions.AuxBlock8.Pf.inBand_of_inBand0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:24.344212+00:00
-- url     : https://prove2.me/theorems/80287b09-7ee2-5328-a925-f9b7b77a037a
-- title:
--   Pf: in Band of in Band0
-- statement:
--   The Pf construction uses the in Band of in Band0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L174-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L174-L181

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.inBand_of_inBand0 (D : D7) (K : Consts) (s : Scale) (h : rho D K s ≤ rhoB D K s) (p : ℕ)
    (hb : InBand0 D K s p) : InBand D K s p := by sorry
