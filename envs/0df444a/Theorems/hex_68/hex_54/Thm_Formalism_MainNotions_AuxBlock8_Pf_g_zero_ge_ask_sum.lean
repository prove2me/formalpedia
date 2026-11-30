-- Prove2me | Theorems.hex_68.hex_54.Thm_Formalism_MainNotions_AuxBlock8_Pf_g_zero_ge_ask_sum
-- name    : Formalism.MainNotions.AuxBlock8.Pf.g_zero_ge_ask_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:21.912683+00:00
-- url     : https://prove2.me/theorems/6854f99a-0e7a-5d6c-b798-515c2df8fb4e
-- title:
--   Pf: g zero ge ask sum
-- statement:
--   The Pf construction uses the g zero ge ask sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L401-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L401-L431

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

theorem Formalism.MainNotions.AuxBlock8.Pf.g_zero_ge_ask_sum (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (hW : InWin L a b)
    (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t0 : HH D)
    (hEx : ∀ s ∈ topsOn X p t0, ∀ e, Excl D p s e → (a s : ℝ) / (p : ℝ) ^ e ≤ fill X b j (partner D p s e)) :
    ∑ s ∈ topsOn X p t0, (askP X a b p j s - 3 * cG L * Real.logb p (2 * L.sc.a)) - dl X K p t0 ≤
      g0 X K a b p j t0 := by sorry
