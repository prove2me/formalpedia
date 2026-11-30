-- Prove2me | Theorems.hex_86.hex_e2.Thm_PI_ET_sum_eq_range
-- name    : PI.ET.sum_eq_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:29:53.485513+00:00
-- url     : https://prove2.me/theorems/86e24a26-9a1d-4eb7-87cb-943b5f50516c
-- title:
--   ET: sum eq range
-- statement:
--   The ET construction uses the sum eq range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExponentialTriangular/PsumEqRange.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExponentialTriangular/PsumEqRange.lean#L51-L54

import Mathlib
import Definitions.hex_d4.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_SortedSpec
import Definitions.hex_5c.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_PsumEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.ET

theorem PI.ET.sum_eq_range {n : ℕ} (f : Fin n → ℝ) :
    ∑ i, f i = ∑ i ∈ range n, (fun m => if h : m < n then f ⟨m, h⟩ else 0) i := by sorry
