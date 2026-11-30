-- Prove2me | Theorems.hex_92.hex_63.Thm_PIW_MassDataColumns_adaptIn_holds
-- name    : PIW.MassDataColumns.adaptIn_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:09.505623+00:00
-- url     : https://prove2.me/theorems/9263770c-b4f5-50ca-9839-1ffff5104a12
-- title:
--   Mass Data Columns: adapt In holds
-- statement:
--   The Mass Data Columns construction uses the adapt In holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/AdaptedBasisEveryPlace.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/AdaptedBasisEveryPlace.lean#L14-L21

import Definitions.hex_b4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HacFrame
import Definitions.hex_a5.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptInDet
import Definitions.hex_de.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptedBasisEveryPlace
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

theorem PIW.MassDataColumns.adaptIn_holds (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) :
    AdaptIn X hb u p := by sorry
