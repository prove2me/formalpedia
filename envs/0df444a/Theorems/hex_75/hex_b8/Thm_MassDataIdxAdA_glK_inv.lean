-- Prove2me | Theorems.hex_75.hex_b8.Thm_MassDataIdxAdA_glK_inv
-- name    : MassDataIdxAdA.glK_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:54.280834+00:00
-- url     : https://prove2.me/theorems/75b872ca-dd42-5b29-9805-0af94acc20be
-- title:
--   Mass Data Idx Ad A: gl K inv
-- statement:
--   The Mass Data Idx Ad A construction uses the gl K inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L16-L17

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

theorem MassDataIdxAdA.glK_inv (c : GL ι O) : (((glK O c)⁻¹ : GL ι K) : Matrix ι ι K) = ((c⁻¹ : GL ι O) : Matrix ι ι O).map O.subtype := by sorry
