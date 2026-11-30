-- Prove2me | Theorems.hex_db.hex_27.Thm_Formalism_LT_ExpP_norm_natCast_eq
-- name    : Formalism.LT.ExpP.norm_natCast_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:57:06.110735+00:00
-- url     : https://prove2.me/theorems/db27e6ec-69fd-4f90-8c20-e73ce7702d1c
-- title:
--   Exp P: norm nat Cast eq
-- statement:
--   The Exp P construction uses the norm nat Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/NormNatCastOfNotDvd.lean#L39-L49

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

theorem Formalism.LT.ExpP.norm_natCast_eq {p n : ℕ} (hp : p.Prime) (hp1 : ‖(p : K)‖ < 1) (hn : n ≠ 0) :
    ‖(n : K)‖ = ‖(p : K)‖ ^ padicValNat p n := by sorry
