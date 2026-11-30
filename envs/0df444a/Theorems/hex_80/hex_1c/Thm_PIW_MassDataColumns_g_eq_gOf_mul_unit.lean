-- Prove2me | Theorems.hex_80.hex_1c.Thm_PIW_MassDataColumns_g_eq_gOf_mul_unit
-- name    : PIW.MassDataColumns.g_eq_gOf_mul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:55:27.182129+00:00
-- url     : https://prove2.me/theorems/801c17f0-5d0f-5566-9bc4-a481ae911d78
-- title:
--   Mass Data Columns: g eq g Of mul unit
-- statement:
--   The Mass Data Columns construction uses the g eq g Of mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/PrincipalCongruenceLeLevel.lean#L56-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/PrincipalCongruenceLeLevel.lean#L56-L79

import Definitions.hex_1d.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelComponentsSurjective
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}

theorem PIW.MassDataColumns.g_eq_gOf_mul_unit (X : HidaSetting D) (p : TypX X) :
    ∃ w : (p.1.adicCompletionIntegers X.B.I.F)ˣ,
      ((X.B.g : ℕ) : p.1.adicCompletionIntegers X.B.I.F) =
        ((gOf p : ℕ) : p.1.adicCompletionIntegers X.B.I.F) * (w : p.1.adicCompletionIntegers X.B.I.F) := by sorry
