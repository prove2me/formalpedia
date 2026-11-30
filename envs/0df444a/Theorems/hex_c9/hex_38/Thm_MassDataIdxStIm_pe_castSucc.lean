-- Prove2me | Theorems.hex_c9.hex_38.Thm_MassDataIdxStIm_pe_castSucc
-- name    : MassDataIdxStIm.pe_castSucc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:06.254171+00:00
-- url     : https://prove2.me/theorems/c938d982-bf44-571d-bc1e-e77d9d509b87
-- title:
--   Mass Data Idx St Im: pe cast Succ
-- statement:
--   The Mass Data Idx St Im construction uses the pe cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L66-L70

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

theorem MassDataIdxStIm.pe_castSucc (i : Fin r) : pe (k := k) (Fin.castSucc i) = Sum.inl i := by sorry
