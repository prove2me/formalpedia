-- Prove2me | Theorems.hex_8f.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_TT_of_topsOn
-- name    : Formalism.MainNotions.AuxBlock8.Pf.mem_TT_of_topsOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:45:34.223395+00:00
-- url     : https://prove2.me/theorems/8f25d6aa-ad4c-4d63-9ef2-45349da8b26d
-- title:
--   Pf: mem TT of tops On
-- statement:
--   The Pf construction uses the mem TT of tops On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L139-L141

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

theorem Formalism.MainNotions.AuxBlock8.Pf.mem_TT_of_topsOn (X : Inst D L) (p : ℕ) (t0 s : HH D) (hs : s ∈ topsOn X p t0) : s ∈ D.host.TT := by sorry
