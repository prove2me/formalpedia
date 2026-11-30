-- Prove2me | Theorems.hex_a6.hex_4a.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_numStar_ev
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.numStar_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:51.666309+00:00
-- url     : https://prove2.me/theorems/a64a1168-788e-5e65-b5ea-dcb01c163d7f
-- title:
--   St: num Star ev
-- statement:
--   The St construction uses the num Star ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNum.lean#L224-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNum.lean#L224-L323

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St

theorem Formalism.MainNotions.AuxBlock8.Pf.St.numStar_ev (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (hC31 : 0 < C31) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ParameterChoice' D L → ∀ bo : ℝ, SmallB D L K C31 bo → ∀ C : ℝ, CStar eps K C31 ≤ C → NumStar D L K C31 C bo := by sorry
