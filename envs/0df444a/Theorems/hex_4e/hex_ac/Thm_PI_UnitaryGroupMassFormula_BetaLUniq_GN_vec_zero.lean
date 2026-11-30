-- Prove2me | Theorems.hex_4e.hex_ac.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_vec_zero
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.vec_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:06:42.018581+00:00
-- url     : https://prove2.me/theorems/4eacc580-03ac-4092-a2f1-5c486ac47c19
-- title:
--   GN: vec zero
-- statement:
--   The GN construction uses the vec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L39-L53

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
variable {E : Type} [Field E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.vec_zero {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E)
    (h : Z *ᵥ v = 0) (hl : v (Fin.last r) = 0)
    (hd : det Z ≠ 0 ∨ det (Z.submatrix Fin.castSucc Fin.castSucc) ≠ 0) : v = 0 := by sorry
