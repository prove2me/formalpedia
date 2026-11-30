-- Prove2me | Theorems.hex_db.hex_18.Thm_Formalism_LT_ExpP_norm_natCast_of_not_dvd
-- name    : Formalism.LT.ExpP.norm_natCast_of_not_dvd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:50:58.545944+00:00
-- url     : https://prove2.me/theorems/db184ed6-c11f-4844-84f8-6f83e6e5cc06
-- title:
--   Exp P: norm nat Cast of not dvd
-- statement:
--   The Exp P construction uses the norm nat Cast of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean#L15-L37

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

theorem Formalism.LT.ExpP.norm_natCast_of_not_dvd {p m : ℕ} (hp : p.Prime) (hp1 : ‖(p : K)‖ < 1) (hm : ¬ p ∣ m) :
    ‖(m : K)‖ = 1 := by sorry
