-- Prove2me | Theorems.hex_a2.hex_82.Thm_PIW_MassDataColumns_nMat_col_w
-- name    : PIW.MassDataColumns.nMat_col_w
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:46:00.961125+00:00
-- url     : https://prove2.me/theorems/a282a0e7-af4a-59be-bdde-995f32782e5b
-- title:
--   Mass Data Columns: n Mat col w
-- statement:
--   The Mass Data Columns construction uses the n Mat col w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L15-L19

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}

theorem PIW.MassDataColumns.nMat_col_w (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) (i : Fin k) :
    nMat o l g *ᵥ Pi.single (wI i) 1 = coefv o l g i := by sorry
