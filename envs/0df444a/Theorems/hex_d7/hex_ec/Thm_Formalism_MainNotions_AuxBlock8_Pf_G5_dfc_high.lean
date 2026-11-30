-- Prove2me | Theorems.hex_d7.hex_ec.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_dfc_high
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.dfc_high
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:32.448884+00:00
-- url     : https://prove2.me/theorems/d7ecbacc-d51b-5b48-be70-579ab8dbe330
-- title:
--   G5: dfc high
-- statement:
--   The G5 construction uses the dfc high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/DfcHigh.lean#L202-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/DfcHigh.lean#L202-L230

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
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

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.dfc_high (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) {a b : HH D → ℤ} (h : InWin L a b)
    (p : ℕ) (hpX : L.sc.X'' D.R.n < (p : ℝ)) :
    Dfc X K a b p ≤ (D.R.m : ℝ) * ((D.host.TT.card : ℝ) *
      (if (p : ℝ) < L.sc.X'' D.R.n * (1 + thS L) then thW D L.sc * L.sc.w'' D.R.n + L.Sc else 0)) := by sorry
