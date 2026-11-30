-- Prove2me | Theorems.hex_69.hex_e4.Thm_MassDataIdxStIm_flagC_conj
-- name    : MassDataIdxStIm.flagC_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:52:04.976381+00:00
-- url     : https://prove2.me/theorems/69e4315a-be2e-5597-aa11-68d3853b9c0b
-- title:
--   Mass Data Idx St Im: flag C conj
-- statement:
--   The Mass Data Idx St Im construction uses the flag C conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean#L30-L41

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC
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
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}

theorem MassDataIdxStIm.flagC_conj (P Pi M : Matrix n n K) (hP : Pi * P = 1) (hP' : P * Pi = 1) (v : Fin m → n → K) :
    FlagC (P * M * Pi) (fun b => P *ᵥ v b) ↔ FlagC M v := by sorry
