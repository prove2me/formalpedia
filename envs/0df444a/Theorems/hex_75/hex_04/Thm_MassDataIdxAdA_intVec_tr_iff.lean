-- Prove2me | Theorems.hex_75.hex_04.Thm_MassDataIdxAdA_intVec_tr_iff
-- name    : MassDataIdxAdA.intVec_tr_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:56.064971+00:00
-- url     : https://prove2.me/theorems/7504e3c1-8c69-5f1c-913f-a57f7d06c2eb
-- title:
--   Mass Data Idx Ad A: int Vec tr iff
-- statement:
--   The Mass Data Idx Ad A construction uses the int Vec tr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L39-L47

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxAdA
open Matrix
variable {K : Type*} [Field K] (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem MassDataIdxAdA.intVec_tr_iff (c : GL ι O) (w : ι → K) :
    (∀ i, (((glK O c : GL ι K) : Matrix ι ι K)ᵀ *ᵥ w) i ∈ O) ↔ ∀ i, w i ∈ O := by sorry
