-- Prove2me | Theorems.hex_98.hex_e9.Thm_MassDataIdxStIm_mem_sG_iff_flagC
-- name    : MassDataIdxStIm.mem_sG_iff_flagC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:52:08.75695+00:00
-- url     : https://prove2.me/theorems/98e9510d-3492-5c60-a887-390a13d7407d
-- title:
--   Mass Data Idx St Im: mem s G iff flag C
-- statement:
--   The Mass Data Idx St Im construction uses the mem s G iff flag C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean#L71-L74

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
variable {r k : ℕ}

theorem MassDataIdxStIm.mem_sG_iff_flagC (g : GL (Idx r k) K) :
    g ∈ sG K r k ↔ FlagC (g : Matrix (Idx r k) (Idx r k) K) (fun b => Pi.single (pe (k := k) b) (1 : K)) ∧
      FlagC ((g⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)ᵀ (fun b => Pi.single (pf (k := k) b) (1 : K)) := by sorry
