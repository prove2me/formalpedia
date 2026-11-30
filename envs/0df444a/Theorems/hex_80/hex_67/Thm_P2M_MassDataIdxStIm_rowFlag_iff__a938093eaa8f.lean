-- Prove2me | Theorems.hex_80.hex_67.Thm_P2M_MassDataIdxStIm_rowFlag_iff__a938093eaa8f
-- name    : P2M_MassDataIdxStIm_rowFlag_iff__a938093eaa8f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:20:38.980133+00:00
-- url     : https://prove2.me/theorems/8067ddf4-916a-53bb-89e5-dc53e83abc42
-- title:
--   P2 M Mass Data Idx St Im row Flag iff  a938093eaa8f: P2 M Mass Data Idx St Im row Flag iff  a938093eaa8f
-- statement:
--   The P2 M Mass Data Idx St Im row Flag iff  a938093eaa8f construction uses the P2 M Mass Data Idx St Im row Flag iff  a938093eaa8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/RowFlagIff.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/RowFlagIff.lean#L18-L34

import Definitions.hex_86.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSpanSingle
import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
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

theorem P2M_MassDataIdxStIm_rowFlag_iff__a938093eaa8f (m : Matrix (Idx r k) (Idx r k) K) :
    RowFlag m ↔ ∀ b : Fin (r + 1), ∀ i, (∀ a, a < b → i ≠ pf a) →
      m (pf b) i = if i = pf b then 1 else 0 := by sorry

alias «MassDataIdxStIm».«rowFlag_iff'» := P2M_MassDataIdxStIm_rowFlag_iff__a938093eaa8f
