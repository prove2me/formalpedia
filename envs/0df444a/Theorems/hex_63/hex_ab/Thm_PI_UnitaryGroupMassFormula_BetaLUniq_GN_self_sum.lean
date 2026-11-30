-- Prove2me | Theorems.hex_63.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_self_sum
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.self_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:08:50.52546+00:00
-- url     : https://prove2.me/theorems/63abceaa-6eda-5e60-b87a-7ccdcbae8181
-- title:
--   GN: self sum
-- statement:
--   The GN construction uses the self sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L104-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L104-L123

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.self_sum {T : E} (F : FlagG S r T) (c : Fin (r + 1) → E) (a : Fin (r + 1)) :
    ∑ a', c a' * S.hT (F.fvec a) (F.fvec a') =
      (Pi.single (Fin.last r) (-T * c (Fin.last r)) : Fin (r + 1) → E) a := by sorry
