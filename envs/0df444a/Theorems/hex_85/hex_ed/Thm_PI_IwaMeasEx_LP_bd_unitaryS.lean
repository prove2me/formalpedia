-- Prove2me | Theorems.hex_85.hex_ed.Thm_PI_IwaMeasEx_LP_bd_unitaryS
-- name    : PI.IwaMeasEx.LP.bd_unitaryS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:29.62899+00:00
-- url     : https://prove2.me/theorems/85ed6f07-3cf2-552e-81e8-1e110c8b5454
-- title:
--   LP: bd unitary S
-- statement:
--   The LP construction uses the bd unitary S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqOneOfUniLevi.lean#L71-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqOneOfUniLevi.lean#L71-L99

import Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
import Definitions.hex_13.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqOneOfUniLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open Matrix Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.PD
variable {R : Type} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n) (lev : ι → ℕ)
  {Fm Fi : Matrix (Fin n) (Fin n) R}

theorem PI.IwaMeasEx.LP.bd_unitaryS (σ : R →+* R) {a : ℕ} {W T : Matrix ι ι R} (hA : ALev lev a W) (hT : BLo lev T)
    (hU : Formalism.UG.cT σ T * W * T = W) : Formalism.UG.cT σ (bd lev T) * W * bd lev T = W := by sorry
