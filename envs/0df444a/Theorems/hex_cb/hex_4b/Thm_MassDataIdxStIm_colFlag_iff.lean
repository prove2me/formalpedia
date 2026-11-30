-- Prove2me | Theorems.hex_cb.hex_4b.Thm_MassDataIdxStIm_colFlag_iff
-- name    : MassDataIdxStIm.colFlag_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:04.176163+00:00
-- url     : https://prove2.me/theorems/cb4b1959-39d0-5679-9e07-3bf6eef9be93
-- title:
--   Mass Data Idx St Im: col Flag iff
-- statement:
--   The Mass Data Idx St Im construction uses the col Flag iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L80-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L80-L143

import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
import Definitions.hex_86.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSpanSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {K : Type} [Field K] {r k : ℕ}

theorem MassDataIdxStIm.colFlag_iff (m : Matrix (Idx r k) (Idx r k) K) : ColFlag m ↔ ColC m := by sorry
