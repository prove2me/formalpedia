-- Prove2me | Theorems.hex_a9.hex_fa.Thm_MassDataIdxStIm_pe_last
-- name    : MassDataIdxStIm.pe_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:09.070049+00:00
-- url     : https://prove2.me/theorems/a9fa282d-1119-5666-ac2a-09a8ac9db1e9
-- title:
--   Mass Data Idx St Im: pe last
-- statement:
--   The Mass Data Idx St Im construction uses the pe last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L72-L74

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

theorem MassDataIdxStIm.pe_last : pe (r := r) (k := k) (Fin.last r) = zI := by sorry
