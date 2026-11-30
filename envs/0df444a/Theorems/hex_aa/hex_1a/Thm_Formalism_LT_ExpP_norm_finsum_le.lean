-- Prove2me | Theorems.hex_aa.hex_1a.Thm_Formalism_LT_ExpP_norm_finsum_le
-- name    : Formalism.LT.ExpP.norm_finsum_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T09:51:06.276452+00:00
-- url     : https://prove2.me/theorems/aa1a0e3f-8b2d-42fc-9f8e-ac4c392fef60
-- title:
--   Exp P: norm finsum le
-- statement:
--   The Exp P construction uses the norm finsum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean#L71-L77

import Definitions.hex_89.hex_e0.Def_Formalism_TorsionNormIteration_Statement
import Definitions.hex_a6.hex_7b.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_NormNatCastOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.LT Formalism.LT.ExpP
open Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem Formalism.LT.ExpP.norm_finsum_le {g : ℕ → K} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ n, ‖g n‖ ≤ C) :
    ‖∑ᶠ n, g n‖ ≤ C := by sorry
