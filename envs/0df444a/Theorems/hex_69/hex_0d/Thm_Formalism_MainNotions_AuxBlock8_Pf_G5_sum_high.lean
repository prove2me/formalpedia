-- Prove2me | Theorems.hex_69.hex_0d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_high
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.sum_high
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:30.672986+00:00
-- url     : https://prove2.me/theorems/690d8320-e316-5e65-942f-e9468efb8a8f
-- title:
--   G5: sum high
-- statement:
--   The G5 construction uses the sum high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/LatticeChainSuccOfPartial.lean#L118-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/LatticeChainSuccOfPartial.lean#L118-L173

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_3b.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_LatticeChainSuccOfPartial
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.sum_high (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (C bo : ℝ) {a b : HH D → ℤ} (h : InWin L a b)
    (N : PrimeSumNumericFacts D L K C bo) (S : Finset ℕ) (hS : ∀ p ∈ S, L.sc.X'' D.R.n < (p : ℝ)) :
    ∑ p ∈ S, Real.log p * max 0 (Dfc X K a b p) ≤
      1 / 40 * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * (L.sc.a / L.sc.x)) := by sorry
