-- Prove2me | Theorems.hex_bb.hex_ff.Thm_PI_UnitaryGroupMassFormula_LCG_DetIdxW_vecMul_inj
-- name    : PI.UnitaryGroupMassFormula.LCG.DetIdxW.vecMul_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:40:42.779418+00:00
-- url     : https://prove2.me/theorems/bbff59af-7ea7-4260-a233-a455839d4a7d
-- title:
--   Det Idx W: vec Mul inj
-- statement:
--   The Det Idx W construction uses the vec Mul inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/IndexDet.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/IndexDet.lean#L71-L75

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDefs
import Definitions.hex_0a.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_IndexDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LCG
open PI.UnitaryGroupMassFormula.LCG.DetIdxW
variable {K : Type} [Field K] [NumberField K] {k : ℕ}

theorem PI.UnitaryGroupMassFormula.LCG.DetIdxW.vecMul_inj (N : Matrix (Fin k) (Fin k) K) (hN : N.det ≠ 0) {s s' : Fin k → K}
    (h : s ᵥ* N = s' ᵥ* N) : s = s' := by sorry
