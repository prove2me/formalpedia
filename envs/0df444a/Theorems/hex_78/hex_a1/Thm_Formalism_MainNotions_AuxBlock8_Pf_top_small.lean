-- Prove2me | Theorems.hex_78.hex_a1.Thm_Formalism_MainNotions_AuxBlock8_Pf_top_small
-- name    : Formalism.MainNotions.AuxBlock8.Pf.top_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:08:18.667932+00:00
-- url     : https://prove2.me/theorems/78a11325-bcc9-5d07-ba7b-ab91db6422fb
-- title:
--   Pf: top small
-- statement:
--   The Pf construction uses the top small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L521-L559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L521-L559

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

theorem Formalism.MainNotions.AuxBlock8.Pf.top_small (a b : HH D → ℤ) (hW : InWin L a b) (p : ℕ) (hp : p.Prime) (hpX : L.sc.X' ≤ (p : ℝ))
    (s : HH D) (hs : s ∈ D.host.TT) (e : ℕ) (he : 1 ≤ e) :
    (a s : ℝ) / (p : ℝ) ^ e ≤ L.sc.b' + L.sc.b' / L.sc.x := by sorry
