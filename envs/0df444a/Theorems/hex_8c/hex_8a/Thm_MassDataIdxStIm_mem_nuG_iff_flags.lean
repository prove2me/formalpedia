-- Prove2me | Theorems.hex_8c.hex_8a.Thm_MassDataIdxStIm_mem_nuG_iff_flags
-- name    : MassDataIdxStIm.mem_nuG_iff_flags
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:52:11.311133+00:00
-- url     : https://prove2.me/theorems/8c8ab12b-a0fa-55fa-977c-7602142c26a4
-- title:
--   Mass Data Idx St Im: mem nu G iff flags
-- statement:
--   The Mass Data Idx St Im construction uses the mem nu G iff flags property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParUniIffFlags.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParUniIffFlags.lean#L94-L99

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_ba.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParUniIffFlags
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
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {K : Type} [Field K] {r k : ℕ}

theorem MassDataIdxStIm.mem_nuG_iff_flags (g : GL (Idx r k) K) :
    g ∈ nuG K r k ↔ ColFlag (g : Matrix (Idx r k) (Idx r k) K) ∧ ColW (g : Matrix (Idx r k) (Idx r k) K) ∧
      RowFlag ((g⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) := by sorry
