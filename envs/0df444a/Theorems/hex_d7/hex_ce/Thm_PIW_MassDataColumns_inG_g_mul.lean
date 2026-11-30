-- Prove2me | Theorems.hex_d7.hex_ce.Thm_PIW_MassDataColumns_inG_g_mul
-- name    : PIW.MassDataColumns.inG_g_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:45:29.622954+00:00
-- url     : https://prove2.me/theorems/d7ce7b1d-1c95-5e09-91aa-49c04b6ffed3
-- title:
--   Mass Data Columns: in G g mul
-- statement:
--   The Mass Data Columns construction uses the in G g mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/InGMulInt.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/InGMulInt.lean#L33-L34

import Definitions.hex_e9.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_FirstProjMkVecEqMulVec
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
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
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}

theorem PIW.MassDataColumns.inG_g_mul {X : HidaSetting D} {p : TypX X} (y : p.1.adicCompletionIntegers X.B.I.F) :
    InG X p (((gOf p : ℕ) : FpX X p) * (y : FpX X p)) := by sorry
