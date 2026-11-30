-- Prove2me | Theorems.hex_86.hex_35.Thm_Formalism_MainNotions_AuxBlock8_Pf_restHypI_ev
-- name    : Formalism.MainNotions.AuxBlock8.Pf.restHypI_ev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:08:19.933975+00:00
-- url     : https://prove2.me/theorems/8635b5b9-3235-5a77-a784-e991d6a2f6d3
-- title:
--   Pf: rest Hyp I ev
-- statement:
--   The Pf construction uses the rest Hyp I ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L416-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L416-L660

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
set_option maxHeartbeats 2000000

theorem Formalism.MainNotions.AuxBlock8.Pf.restHypI_ev (eps : ℝ) (K : Consts) (hK : K.Nonneg) (Cm C31 : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L), L.sc.x = x → L.sc.eps = eps → TypePrimeSizeConds D L K →
      adm5 D L K (eps / 48) → ArchimedeanSignatureMatching D L K → adm1 D L X C31 → NumMean D L K Cm → RestHypI X K := by sorry
