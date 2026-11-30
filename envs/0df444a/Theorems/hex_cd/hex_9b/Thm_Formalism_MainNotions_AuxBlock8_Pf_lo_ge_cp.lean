-- Prove2me | Theorems.hex_cd.hex_9b.Thm_Formalism_MainNotions_AuxBlock8_Pf_lo_ge_cp
-- name    : Formalism.MainNotions.AuxBlock8.Pf.lo_ge_cp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:09:22.213272+00:00
-- url     : https://prove2.me/theorems/cd9bff3c-87f8-591c-9d66-afee06611824
-- title:
--   Pf: lo ge cp
-- statement:
--   The Pf construction uses the lo ge cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L358-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L358-L392

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.lo_ge_cp (P : ParameterChoice' D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hN : GainBoundConstants K Ce C bo) (p : ℕ)
    (hp : p.Prime) : 3 * cG L * Real.logb p (2 * L.sc.a) ≤ lo K L C bo p := by sorry
